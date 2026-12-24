(* The qualifier language Phi of lambda_lta (tech report, Fig. 13):

     phi ::= true | false | Q(x_i) | not phi | phi /\ phi | phi \/ phi | phi => phi
           | forall (x : t). phi | exists (x : t). phi

   extended with linear integer arithmetic and equality, as used by the .spec
   language ([==], [=], [>], [+], [--]).  Method predicates (qualifiers) and
   abstract refinements (kappa) are uninterpreted function symbols [App].

   This module also provides capture-avoiding substitution, the instantiation of
   abstract refinements (used by E-infer), the one-point quantifier
   simplification used before calling the solver, and the SMT-LIB2 encoding. *)

type sort =
  | SInt
  | SBool
  | SU of string  (* uninterpreted: lists, strings, chars and declared types *)

type expr =
  | Var of string
  | IntLit of int
  | BoolLit of bool
  | App of string * expr list  (* qualifier / abstract refinement application *)
  | Add of expr * expr
  | Sub of expr * expr
  | Eq of expr * expr  (* [=] and [==] of the spec language *)
  | Gt of expr * expr
  | Not of expr
  | And of expr list
  | Or of expr list
  | Imp of expr * expr
  | Iff of expr * expr
  | Forall of (string * sort) list * expr
  | Exists of (string * sort) list * expr

module SS = Set.Make (String)

let tt = BoolLit true
let ff = BoolLit false

(* ------------------------------------------------------------------------ *)
(* Fresh names.  Generated names contain '#', which the .spec lexer never
   produces, so they cannot clash with user identifiers. *)

let counter = ref 0

let base_name x =
  match String.index_opt x '#' with Some i -> String.sub x 0 i | None -> x

let fresh x =
  incr counter;
  Printf.sprintf "%s#%d" (base_name x) !counter

(* ------------------------------------------------------------------------ *)
(* Free variables and qualifier symbols. *)

let rec fv e =
  match e with
  | Var x -> SS.singleton x
  | IntLit _ | BoolLit _ -> SS.empty
  | App (_, l) | And l | Or l ->
      List.fold_left (fun s a -> SS.union s (fv a)) SS.empty l
  | Add (a, b) | Sub (a, b) | Eq (a, b) | Gt (a, b) | Imp (a, b) | Iff (a, b) ->
      SS.union (fv a) (fv b)
  | Not a -> fv a
  | Forall (bs, a) | Exists (bs, a) ->
      SS.diff (fv a) (SS.of_list (List.map fst bs))

let rec quals_acc e acc =
  match e with
  | Var _ | IntLit _ | BoolLit _ -> acc
  | App (f, l) -> List.fold_left (fun acc a -> quals_acc a acc) (SS.add f acc) l
  | And l | Or l -> List.fold_left (fun acc a -> quals_acc a acc) acc l
  | Add (a, b) | Sub (a, b) | Eq (a, b) | Gt (a, b) | Imp (a, b) | Iff (a, b) ->
      quals_acc a (quals_acc b acc)
  | Not a | Forall (_, a) | Exists (_, a) -> quals_acc a acc

let quals e = quals_acc e SS.empty

(* ------------------------------------------------------------------------ *)
(* Capture-avoiding simultaneous substitution [s] = [(x, e); ...]. *)

let range_fv s = List.fold_left (fun acc (_, e) -> SS.union acc (fv e)) SS.empty s

let rec subst s e =
  if s = [] then e
  else
    match e with
    | Var x -> ( match List.assoc_opt x s with Some e' -> e' | None -> e)
    | IntLit _ | BoolLit _ -> e
    | App (f, l) -> App (f, List.map (subst s) l)
    | Add (a, b) -> Add (subst s a, subst s b)
    | Sub (a, b) -> Sub (subst s a, subst s b)
    | Eq (a, b) -> Eq (subst s a, subst s b)
    | Gt (a, b) -> Gt (subst s a, subst s b)
    | Not a -> Not (subst s a)
    | And l -> And (List.map (subst s) l)
    | Or l -> Or (List.map (subst s) l)
    | Imp (a, b) -> Imp (subst s a, subst s b)
    | Iff (a, b) -> Iff (subst s a, subst s b)
    | Forall (bs, a) ->
        let bs, a = subst_binders s bs a in
        Forall (bs, a)
    | Exists (bs, a) ->
        let bs, a = subst_binders s bs a in
        Exists (bs, a)

and subst_binders s bs body =
  let names = List.map fst bs in
  let s = List.filter (fun (x, _) -> not (List.mem x names)) s in
  if s = [] then (bs, body)
  else
    let rng = range_fv s in
    let ren = ref [] in
    let bs =
      List.map
        (fun (b, so) ->
          if SS.mem b rng then (
            let b' = fresh b in
            ren := (b, Var b') :: !ren;
            (b', so))
          else (b, so))
        bs
    in
    (bs, subst (!ren @ s) body)

let rename x y e = if x = y then e else subst [ (x, Var y) ] e

(* Rename the binders of a quantifier that occur in [avoid]. *)
let avoid_binders avoid bs body =
  let ren = ref [] in
  let bs =
    List.map
      (fun (b, so) ->
        if SS.mem b avoid then (
          let b' = fresh b in
          ren := (b, Var b') :: !ren;
          (b', so))
        else (b, so))
      bs
  in
  (bs, subst !ren body)

(* ------------------------------------------------------------------------ *)
(* Abstract refinements (Vazou et al., "Abstract Refinement Types"; tech report
   Fig. 13, refinement variables Q).  [inst_kappa p params body e] replaces every
   application p(e1..en) in [e] by body[e1..en/params].  This is the
   substitution sigma[P/Q] of rule T-Inst-P, and the M_kappa of rule E-infer. *)

let inst_kappa p params body e =
  let avoid = SS.diff (fv body) (SS.of_list params) in
  let n = List.length params in
  let rec go e =
    match e with
    | App (q, args) when q = p && List.length args = n ->
        subst (List.combine params (List.map go args)) body
    | App (q, args) -> App (q, List.map go args)
    | Var _ | IntLit _ | BoolLit _ -> e
    | Add (a, b) -> Add (go a, go b)
    | Sub (a, b) -> Sub (go a, go b)
    | Eq (a, b) -> Eq (go a, go b)
    | Gt (a, b) -> Gt (go a, go b)
    | Not a -> Not (go a)
    | And l -> And (List.map go l)
    | Or l -> Or (List.map go l)
    | Imp (a, b) -> Imp (go a, go b)
    | Iff (a, b) -> Iff (go a, go b)
    | Forall (bs, a) ->
        let bs, a = avoid_binders avoid bs a in
        Forall (bs, go a)
    | Exists (bs, a) ->
        let bs, a = avoid_binders avoid bs a in
        Exists (bs, go a)
  in
  go e

(* ------------------------------------------------------------------------ *)
(* Boolean simplification (equivalence preserving). *)

let is_formula = function
  | BoolLit _ | Eq _ | Gt _ | Not _ | And _ | Or _ | Imp _ | Iff _ | Forall _
  | Exists _ ->
      true
  | Var _ | IntLit _ | App _ | Add _ | Sub _ -> false

let dedup l =
  let rec go seen = function
    | [] -> List.rev seen
    | x :: r -> if List.mem x seen then go seen r else go (x :: seen) r
  in
  go [] l

let mk_not = function BoolLit b -> BoolLit (not b) | Not a -> a | a -> Not a

let mk_and l =
  let l = List.concat_map (function And l' -> l' | x -> [ x ]) l in
  if List.mem ff l then ff
  else
    match dedup (List.filter (fun x -> x <> tt) l) with
    | [] -> tt
    | [ x ] -> x
    | l -> And l

let mk_or l =
  let l = List.concat_map (function Or l' -> l' | x -> [ x ]) l in
  if List.mem tt l then tt
  else
    match dedup (List.filter (fun x -> x <> ff) l) with
    | [] -> ff
    | [ x ] -> x
    | l -> Or l

let mk_imp a b =
  match (a, b) with
  | BoolLit true, _ -> b
  | BoolLit false, _ -> tt
  | _, BoolLit true -> tt
  | _, BoolLit false -> mk_not a
  | _ -> if a = b then tt else Imp (a, b)

let mk_iff a b =
  if a = b then tt
  else
    match (a, b) with
    | BoolLit true, x | x, BoolLit true -> x
    | BoolLit false, x | x, BoolLit false -> mk_not x
    | _ -> Iff (a, b)

let mk_eq a b =
  if a = b then tt
  else
    match (a, b) with
    | IntLit x, IntLit y -> BoolLit (x = y)
    | BoolLit x, BoolLit y -> BoolLit (x = y)
    | x, BoolLit true when is_formula x -> x
    | BoolLit true, x when is_formula x -> x
    | x, BoolLit false when is_formula x -> mk_not x
    | BoolLit false, x when is_formula x -> mk_not x
    | _ -> Eq (a, b)

let rec simp e =
  match e with
  | Var _ | IntLit _ | BoolLit _ -> e
  | App (f, l) -> App (f, List.map simp l)
  | Add (a, b) -> Add (simp a, simp b)
  | Sub (a, b) -> Sub (simp a, simp b)
  | Eq (a, b) -> mk_eq (simp a) (simp b)
  | Gt (a, b) -> (
      match (simp a, simp b) with
      | IntLit x, IntLit y -> BoolLit (x > y)
      | a, b -> if a = b then ff else Gt (a, b))
  | Not a -> mk_not (simp a)
  | And l -> mk_and (List.map simp l)
  | Or l -> mk_or (List.map simp l)
  | Imp (a, b) -> mk_imp (simp a) (simp b)
  | Iff (a, b) -> mk_iff (simp a) (simp b)
  | Forall (bs, a) -> (
      match simp a with
      | BoolLit _ as c -> c
      | a -> (
          let f = fv a in
          match List.filter (fun (b, _) -> SS.mem b f) bs with
          | [] -> a
          | bs -> Forall (bs, a)))
  | Exists (bs, a) -> (
      match simp a with
      | BoolLit _ as c -> c
      | a -> (
          let f = fv a in
          match List.filter (fun (b, _) -> SS.mem b f) bs with
          | [] -> a
          | bs -> Exists (bs, a)))

let rec conjuncts e = match e with And l -> List.concat_map conjuncts l | _ -> [ e ]

(* ------------------------------------------------------------------------ *)
(* One-point rule (equivalence preserving; it only gives the solver good
   instantiation triggers):
     forall x. (x = e /\ A) => B   ~>  (A => B)[e/x]
     exists x. x = e /\ A          ~>  A[e/x]
   An integer binder is also eliminated when it occurs exactly once, with unit
   coefficient, in a linear equation (e.g. [i + j + 1 == llen(l)]). *)

let lin_terms e acc0 sign0 =
  let rec go sign e acc =
    match e with
    | Add (a, b) -> go sign a (go sign b acc)
    | Sub (a, b) -> go sign a (go (-sign) b acc)
    | _ -> (sign, e) :: acc
  in
  go sign0 e acc0

let isolate lhs rhs b =
  let terms = lin_terms lhs (lin_terms rhs [] (-1)) 1 in
  let hits, others = List.partition (fun (_, t) -> t = Var b) terms in
  match hits with
  | [ (sb, _) ] when List.for_all (fun (_, t) -> not (SS.mem b (fv t))) others ->
      Some
        (List.fold_left
           (fun acc (s, t) -> if -sb * s > 0 then Add (acc, t) else Sub (acc, t))
           (IntLit 0) others)
  | _ -> None

let definition conjs (b, so) =
  List.find_map
    (fun c ->
      match c with
      | Eq (Var x, e) when x = b && not (SS.mem b (fv e)) -> Some e
      | Eq (e, Var x) when x = b && not (SS.mem b (fv e)) -> Some e
      | Eq (l, r) when so = SInt -> isolate l r b
      | _ -> None)
    conjs

let rec one_point e =
  match e with
  | Var _ | IntLit _ | BoolLit _ -> e
  | App (f, l) -> App (f, List.map one_point l)
  | Add (a, b) -> Add (one_point a, one_point b)
  | Sub (a, b) -> Sub (one_point a, one_point b)
  | Eq (a, b) -> Eq (one_point a, one_point b)
  | Gt (a, b) -> Gt (one_point a, one_point b)
  | Not a -> Not (one_point a)
  | And l -> And (List.map one_point l)
  | Or l -> Or (List.map one_point l)
  | Imp (a, b) -> Imp (one_point a, one_point b)
  | Iff (a, b) -> Iff (one_point a, one_point b)
  | Forall (bs, body) ->
      let hyps = function Imp (a, _) -> conjuncts a | _ -> [] in
      elim bs (one_point body) hyps (fun bs b -> Forall (bs, b))
  | Exists (bs, body) ->
      elim bs (one_point body) conjuncts (fun bs b -> Exists (bs, b))

and elim bs body hyps mk =
  let rec loop bs body =
    let cands = hyps body in
    let rec pick = function
      | [] -> None
      | (b, so) :: rest -> (
          match definition cands (b, so) with
          | Some d -> Some (b, d)
          | None -> pick rest)
    in
    match pick bs with
    | Some (b, d) ->
        loop (List.filter (fun (x, _) -> x <> b) bs) (simp (subst [ (b, d) ] body))
    | None -> (bs, body)
  in
  let bs, body = loop bs body in
  if bs = [] then body else mk bs body

(* ------------------------------------------------------------------------ *)
(* Printing in the concrete syntax of the .spec language. *)

let sort_to_string = function SInt -> "int" | SBool -> "bool" | SU s -> s

let rec to_string e =
  let par e =
    match e with
    | Var _ | IntLit _ | BoolLit _ | App _ -> to_string e
    | _ -> "(" ^ to_string e ^ ")"
  in
  let binds bs =
    String.concat ", "
      (List.map (fun (b, s) -> "(" ^ b ^ " : " ^ sort_to_string s ^ ")") bs)
  in
  match e with
  | Var x -> x
  | IntLit n -> string_of_int n
  | BoolLit b -> string_of_bool b
  | App (f, l) -> f ^ " (" ^ String.concat ", " (List.map to_string l) ^ ")"
  | Add (a, b) -> par a ^ " + " ^ par b
  | Sub (a, b) -> par a ^ " -- " ^ par b
  | Eq (a, b) -> par a ^ " = " ^ par b
  | Gt (a, b) -> par a ^ " > " ^ par b
  | Not a -> "not " ^ par a
  | And [] -> "true"
  | And l -> String.concat " /\\ " (List.map par l)
  | Or [] -> "false"
  | Or l -> String.concat " \\/ " (List.map par l)
  | Imp (a, b) -> par a ^ " => " ^ par b
  | Iff (a, b) -> par a ^ " <=> " ^ par b
  | Forall (bs, a) -> "\\" ^ binds bs ^ ". " ^ par a
  | Exists (bs, a) -> "exists " ^ binds bs ^ ". " ^ par a

(* ------------------------------------------------------------------------ *)
(* SMT-LIB2 encoding.  Free (program) variables are prefixed "p_", bound
   variables "b_", qualifiers "q_"; so a binder can never capture a program
   variable even when the source names coincide. *)

let sanitize s =
  let b = Buffer.create (String.length s + 4) in
  String.iter
    (fun c ->
      match c with
      | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> Buffer.add_char b c
      | '#' -> Buffer.add_string b "_H"
      | '\'' -> Buffer.add_string b "_Q"
      | c -> Buffer.add_string b (Printf.sprintf "_%02x" (Char.code c)))
    s;
  Buffer.contents b

let smt_sort = function SInt -> "Int" | SBool -> "Bool" | SU s -> sanitize s
let smt_var x = "p_" ^ sanitize x
let smt_qual f = "q_" ^ sanitize f

let rec to_smt bound e =
  let go = to_smt bound in
  let nary op = function
    | [] -> if op = "and" then "true" else "false"
    | [ x ] -> go x
    | l -> "(" ^ op ^ " " ^ String.concat " " (List.map go l) ^ ")"
  in
  let quant q bs a =
    let bound = List.fold_left (fun s (b, _) -> SS.add b s) bound bs in
    "(" ^ q ^ " ("
    ^ String.concat " "
        (List.map (fun (b, s) -> "(b_" ^ sanitize b ^ " " ^ smt_sort s ^ ")") bs)
    ^ ") " ^ to_smt bound a ^ ")"
  in
  match e with
  | Var x -> if SS.mem x bound then "b_" ^ sanitize x else smt_var x
  | IntLit n -> if n >= 0 then string_of_int n else "(- " ^ string_of_int (-n) ^ ")"
  | BoolLit b -> if b then "true" else "false"
  | App (f, []) -> smt_qual f
  | App (f, l) -> "(" ^ smt_qual f ^ " " ^ String.concat " " (List.map go l) ^ ")"
  | Add (a, b) -> "(+ " ^ go a ^ " " ^ go b ^ ")"
  | Sub (a, b) -> "(- " ^ go a ^ " " ^ go b ^ ")"
  | Eq (a, b) | Iff (a, b) -> "(= " ^ go a ^ " " ^ go b ^ ")"
  | Gt (a, b) -> "(> " ^ go a ^ " " ^ go b ^ ")"
  | Not a -> "(not " ^ go a ^ ")"
  | And l -> nary "and" l
  | Or l -> nary "or" l
  | Imp (a, b) -> "(=> " ^ go a ^ " " ^ go b ^ ")"
  | Forall ([], a) | Exists ([], a) -> go a
  | Forall (bs, a) -> quant "forall" bs a
  | Exists (bs, a) -> quant "exists" bs a

let rec binder_sorts e acc =
  match e with
  | Var _ | IntLit _ | BoolLit _ -> acc
  | App (_, l) | And l | Or l -> List.fold_left (fun acc a -> binder_sorts a acc) acc l
  | Add (a, b) | Sub (a, b) | Eq (a, b) | Gt (a, b) | Imp (a, b) | Iff (a, b) ->
      binder_sorts a (binder_sorts b acc)
  | Not a -> binder_sorts a acc
  | Forall (bs, a) | Exists (bs, a) -> binder_sorts a (List.map snd bs @ acc)
