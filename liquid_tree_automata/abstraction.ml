(* Goal-directed search: a measure abstraction of terms (not in the paper).

   The abstract value of a base-typed term records, for each measure of its
   type, an affine expression over the query's inputs, when its refinement
   determines one:

       measure "#v"   the value itself (int terms),
       measure m      m(v) for a unary int-valued qualifier m of the type
                      (e.g. llen for [int]).

   Atoms of the affine expressions are ground over the inputs: an int input
   x, a measure of an input m(z), or an opaque qualifier application whose
   arguments are inputs or affine expressions (nth(z, x + 1)).

   Abstract values are read off the equalities of a refinement (conjuncts
   lhs = rhs, after one-point simplification, in which one measure of v occurs
   with coefficient +-1 and everything else has an abstract value).  For an
   application this gives the transfer function of the head: the result
   refinement with the formals replaced by the arguments, whose measures are
   looked up in the arguments' abstract values.  Transfers are memoized on the
   head and the arguments' abstract values (Sec. 6.3 of the design note: no
   SMT call per term).

   Soundness.  An abstract value is implied by the term's summary.  A term
   whose value for measure m differs from the goal's for some input
   satisfying the query's precondition Pre (Pre |/= a = g, decided by one SMT
   query per distinct difference a - g, memoized) cannot satisfy the goal,
   provided every component's postcondition is satisfiable for all arguments
   satisfying its precondition (so the summary of a well-typed term constrains
   no input).  Unknown answers never reject. *)

open Logic
module SM = Map.Make (String)

(* ------------------------------------------------------------------------ *)
(* affine expressions *)

type lin = { c : int; m : int SM.t }  (* c + sum_a m(a) * a *)

let lconst c = { c; m = SM.empty }
let latom a = { c = 0; m = SM.singleton a 1 }

let ladd l1 l2 =
  {
    c = l1.c + l2.c;
    m = SM.union (fun _ a b -> if a + b = 0 then None else Some (a + b)) l1.m l2.m;
  }

let lscale k l = if k = 0 then lconst 0 else { c = k * l.c; m = SM.map (fun a -> k * a) l.m }
let lsub l1 l2 = ladd l1 (lscale (-1) l2)

let lin_str l =
  let ts =
    SM.bindings l.m
    |> List.map (fun (a, k) -> if k = 1 then a else Printf.sprintf "%d*%s" k a)
  in
  match (ts, l.c) with
  | [], c -> string_of_int c
  | ts, 0 -> String.concat "+" ts
  | ts, c -> String.concat "+" ts ^ "+" ^ string_of_int c

(* the logical expression of an atom, for the SMT decision *)
let atom_expr : (string, expr) Hashtbl.t = Hashtbl.create 64

let rec times k e = if k = 1 then e else Add (e, times (k - 1) e)

let lin_expr l =
  SM.fold
    (fun a k acc ->
      let e = Hashtbl.find atom_expr a in
      if k > 0 then Add (acc, times k e) else Sub (acc, times (-k) e))
    l.m (IntLit l.c)

(* ------------------------------------------------------------------------ *)
(* abstract values *)

type aval = lin SM.t  (* measure -> value *)

let top : aval = SM.empty

let aval_str (a : aval) =
  String.concat ";" (List.map (fun (m, l) -> m ^ "=" ^ lin_str l) (SM.bindings a))

let value_m = "#v"

(* Resolution of the variables of a refinement: [resolve w m] is the value of
   measure m of the term named w; [inputs] are the query arguments, which keep
   their identity inside opaque atoms. *)
type env = { vv : string; resolve : string -> string -> lin option; inputs : SS.t }

let is_self a = String.length a > 0 && a.[0] = '@'

let rec linearize env e : lin option =
  let ( let* ) = Option.bind in
  match e with
  | IntLit n -> Some (lconst n)
  | Add (a, b) ->
      let* x = linearize env a in
      let* y = linearize env b in
      Some (ladd x y)
  | Sub (a, b) ->
      let* x = linearize env a in
      let* y = linearize env b in
      Some (lsub x y)
  | Var w when w = env.vv -> Some (latom ("@" ^ value_m))
  | Var w -> env.resolve w value_m
  | App (m, [ Var w ]) when w = env.vv -> Some (latom ("@" ^ m))
  | App (m, [ Var w ]) when env.resolve w m <> None -> env.resolve w m
  | App (q, args) ->
      (* an opaque atom, ground over the inputs *)
      let ground a =
        match a with
        | Var w when SS.mem w env.inputs -> Some (w, Var w)
        | _ -> (
            match linearize env a with
            | Some l when not (SM.exists (fun x _ -> is_self x) l.m) -> Some (lin_str l, lin_expr l)
            | _ -> None)
      in
      let gs = List.map ground args in
      if List.for_all Option.is_some gs then (
        let gs = List.map Option.get gs in
        let name = q ^ "(" ^ String.concat "," (List.map fst gs) ^ ")" in
        if not (Hashtbl.mem atom_expr name) then
          Hashtbl.replace atom_expr name (App (q, List.map snd gs));
        Some (latom name))
      else None
  | _ -> None

(* the abstract value of v determined by the equalities of phi *)
let extract env (phi : expr) : aval =
  List.fold_left
    (fun acc c ->
      match c with
      | Eq (a, b) -> (
          match (linearize env a, linearize env b) with
          | Some x, Some y -> (
              let d = lsub x y in
              match SM.bindings (SM.filter (fun a _ -> is_self a) d.m) with
              | [ (s, k) ] when k = 1 || k = -1 ->
                  let rest = { d with m = SM.remove s d.m } in
                  let value = if k = 1 then lscale (-1) rest else rest in
                  let meas = String.sub s 1 (String.length s - 1) in
                  if SM.mem meas acc then acc else SM.add meas value acc
              | _ -> acc)
          | _ -> acc)
      | _ -> acc)
    top
    (conjuncts (simp (one_point (simp phi))))

(* ------------------------------------------------------------------------ *)
(* comparison with the goal *)

type decision = Entailed | Refuted | Unknown

let n_queries = ref 0
let eq_memo : (string, decision) Hashtbl.t = Hashtbl.create 64

(* Pre |= a = g ? *)
let decide ~decls ~pre (a : lin) (g : lin) : decision =
  let d = lsub a g in
  if SM.is_empty d.m then if d.c = 0 then Entailed else Refuted
  else
    let key = lin_str d in
    match Hashtbl.find_opt eq_memo key with
    | Some r -> r
    | None ->
        incr n_queries;
        let saved = !Smt.tag in
        Smt.tag := "abs";
        let r =
          try
            match Smt.valid ~decls pre (Eq (lin_expr d, IntLit 0)) with
            | Smt.Valid -> Entailed
            | Smt.Invalid -> Refuted
            | Smt.Undecided -> Unknown
          with Smt.Undeclared _ -> Unknown
        in
        Smt.tag := saved;
        Hashtbl.replace eq_memo key r;
        r

(* can a term with abstract value [a] satisfy a goal with abstract value [g]? *)
let compatible ~decls ~pre (a : aval) (g : aval) =
  SM.for_all
    (fun m gv -> match SM.find_opt m a with Some av -> decide ~decls ~pre av gv <> Refuted | None -> true)
    g

let reset () =
  Hashtbl.reset eq_memo;
  n_queries := 0
