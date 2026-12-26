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

   Contents.  For a content qualifier q : t -> int -> int (nth on [int]), the
   abstract value also records the element q(v, p) at a few probe positions p
   (affine expressions over the inputs), as measures "q@p".  An element is
   found by evaluating the clauses of the refinement at p
   (forall i. guard(i) => q(v, f(i)) = rhs(i), or a ground q(v, e) = rhs):
   the clause applies when Pre entails its guard at p, and its right-hand side
   is evaluated in the arguments (recursively for q(arg, e')).  The element
   of an input list z is the opaque atom q(z, p).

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
type env = {
  vv : string;
  resolve : string -> string -> lin option;
  inputs : SS.t;
  cquals : SS.t;  (* content qualifiers q : t -> int -> int *)
  elem : string -> string -> lin -> lin option;  (* elem w q p: q(w, p) for a term variable w *)
  self_val : string -> lin option;  (* known measures of v itself *)
}

let no_elem _ _ _ = None
let no_self _ = None

let mk_env ?(cquals = SS.empty) ?(elem = no_elem) ?(self_val = no_self) ~vv ~resolve ~inputs () =
  { vv; resolve; inputs; cquals; elem; self_val }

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
  | Var w when w = env.vv -> (
      match env.self_val value_m with Some l -> Some l | None -> Some (latom ("@" ^ value_m)))
  | Var w -> env.resolve w value_m
  | App (m, [ Var w ]) when w = env.vv -> (
      match env.self_val m with Some l -> Some l | None -> Some (latom ("@" ^ m)))
  | App (m, [ Var w ]) when env.resolve w m <> None -> env.resolve w m
  | App (q, [ Var w; e ]) when SS.mem q env.cquals && w <> env.vv && not (SS.mem w env.inputs) -> (
      (* an element of a term: its content at position e *)
      match linearize env e with
      | Some p when not (SM.exists (fun x _ -> is_self x) p.m) -> env.elem w q p
      | _ -> None)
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

let content_m q (p : lin) = q ^ "@" ^ lin_str p

let ground env e =
  match linearize env e with
  | Some l when not (SM.exists (fun x _ -> is_self x) l.m) -> Some l
  | _ -> None

(* q(v, e) for a content qualifier q *)
let content_app env e =
  match e with
  | App (q, [ Var w; i ]) when SS.mem q env.cquals && w = env.vv -> Some (q, i)
  | _ -> None

(* the abstract value of v determined by the equalities of phi *)
let extract env (phi : expr) : aval =
  List.fold_left
    (fun acc c ->
      match c with
      | Eq (a, b) when content_app env a <> None || content_app env b <> None -> (
          (* a ground element q(v, e) = rhs *)
          let (q, i), rhs =
            match content_app env a with Some qi -> (qi, b) | None -> (Option.get (content_app env b), a)
          in
          match (ground env i, ground env rhs) with
          | Some p, Some r ->
              let m = content_m q p in
              if SM.mem m acc then acc else SM.add m r acc
          | _ -> acc)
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

(* Pre |= fact, for a fact over the inputs (memoized) *)
let ent_memo : (string, bool) Hashtbl.t = Hashtbl.create 256

let entails ~decls ~pre (fact : expr) =
  let fact = simp fact in
  if fact = tt then true
  else if fact = ff then false
  else
    let key = to_string fact in
    match Hashtbl.find_opt ent_memo key with
    | Some r -> r
    | None ->
        incr n_queries;
        let saved = !Smt.tag in
        Smt.tag := "abs";
        let r = try Smt.valid ~decls pre fact = Smt.Valid with Smt.Undeclared _ -> false in
        Smt.tag := saved;
        Hashtbl.replace ent_memo key r;
        r

(* a guard conjunct as a fact over the inputs *)
let ground_fact env c =
  let ( let* ) = Option.bind in
  let rec go c =
    match c with
    | BoolLit _ -> Some c
    | Gt (a, b) ->
        let* x = ground env a in
        let* y = ground env b in
        Some (Gt (lin_expr x, lin_expr y))
    | Eq (a, b) ->
        let* x = ground env a in
        let* y = ground env b in
        Some (Eq (lin_expr x, lin_expr y))
    | Not a ->
        let* x = go a in
        Some (Not x)
    | And l ->
        let fs = List.map go l in
        if List.for_all Option.is_some fs then Some (And (List.map Option.get fs)) else None
    | _ -> None
  in
  go c

(* q(v, p) according to the clauses of phi:
     forall bs. guard => q(v, f(b)) = rhs     (f affine in one binder b)
     forall bs. q(v, f(b)) = rhs
     q(v, e) = rhs                            (ground)
   The clause applies when Pre entails its guard at b = f^-1(p). *)
let clause_elem env ~decls ~pre (phi : expr) (q : string) (p : lin) : lin option =
  let binder_env bs =
    let names = List.map fst bs in
    {
      env with
      resolve =
        (fun w m -> if List.mem w names && m = value_m then Some (latom ("?" ^ w)) else env.resolve w m);
    }
  in
  let try_clause bs guard lhs rhs =
    match lhs with
    | App (q', [ Var w; e ]) when q' = q && w = env.vv -> (
        if bs = [] then
          let guard_ok () =
            match ground_fact env (simp guard) with Some g -> entails ~decls ~pre g | None -> false
          in
          match ground env e with
          | Some i
            when ((SM.is_empty (lsub i p).m && (lsub i p).c = 0)
                 || entails ~decls ~pre (Eq (lin_expr i, lin_expr p)))
                 && guard_ok () ->
              ground env rhs
          | _ -> None
        else
          let benv = binder_env bs in
          match linearize benv e with
          | None -> None
          | Some fe -> (
              let bvars = SM.filter (fun a _ -> String.length a > 0 && a.[0] = '?') fe.m in
              match SM.bindings bvars with
              | [ (bname, k) ] when k = 1 || k = -1 ->
                  (* k * b + rest = p  ==>  b = k * (p - rest) *)
                  let rest = { fe with m = SM.remove bname fe.m } in
                  if SM.exists (fun x _ -> is_self x) rest.m then None
                  else
                    let bval = lscale k (lsub p rest) in
                    let b = String.sub bname 1 (String.length bname - 1) in
                    let sub = [ (b, lin_expr bval) ] in
                    let guard = simp (subst sub guard) and rhs = subst sub rhs in
                    let others = List.filter (fun (x, _) -> x <> b) bs in
                    let fvs = SS.union (fv guard) (fv rhs) in
                    if List.exists (fun (x, _) -> SS.mem x fvs) others then None
                    else (
                      match ground_fact env guard with
                      | Some g when entails ~decls ~pre g -> ground env rhs
                      | _ -> None)
              | _ -> None))
    | _ -> None
  in
  let attempt bs guard a b =
    match try_clause bs guard a b with Some r -> Some r | None -> try_clause bs guard b a
  in
  List.find_map
    (fun c ->
      match c with
      | Forall (bs, Imp (g, Eq (a, b))) -> attempt bs g a b
      | Forall (bs, Eq (a, b)) -> attempt bs tt a b
      | Imp (g, Eq (a, b)) -> attempt [] g a b
      | Eq (a, b) -> attempt [] tt a b
      | _ -> None)
    (conjuncts (simp (one_point (simp phi))))

let reset () =
  Hashtbl.reset eq_memo;
  Hashtbl.reset ent_memo;
  n_queries := 0
