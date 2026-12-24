(* Satisfaction of transition constraints,  f t_i |= psi  (Sec. 2, Fig. 6):
   syntactic equality constraints map to equality of symbols (the syntactic
   intersection, rule p-syn-eq), semantic entailment constraints to logical
   entailment under the interpretation of the environment (the semantic
   intersection of Eq. (4), rule p-sem-ent):

     inter_sem^psi(delta_i, delta_j) = delta_i  if  [[Gamma]] /\ [[theta]].phi_i ==> phi_j
                                       bottom   otherwise

   where Gamma is related to the automaton by R (Fig. 20).  Substitutions
   theta = [p/p'] map the symbol at p' to the symbol at p (Eq. 3). *)

open Lta
open Logic

type obligation = {
  o_decls : (string * sort) list;
  o_hyps : expr list;
  o_goal : expr;
}

exception Fail of obligation option

type env = {
  stack : (expr -> expr) list;  (* substitutions, innermost first *)
  assums : expr list;
  vsorts : (string * sort) list;
}

let empty_env = { stack = []; assums = []; vsorts = [] }
let apply env e = List.fold_left (fun e f -> f e) e env.stack

let rec drop_last = function [] | [ _ ] -> [] | x :: r -> x :: drop_last r

let prim_sort d = match d.sym with Prim b -> Some (Rtype.sort_of b) | _ -> None

(* (value variable, sort) of the type transition at [p] (a Ty_base) *)
let base_info d p =
  match (try Some (the_trans_at d p) with Position_error _ -> None) with
  | Some t when t.sym = Ty_base -> (
      match the_trans t.children.(1) with
      | Some pt -> (
          match prim_sort pt with Some s -> [ (symbol_name t, s) ] | None -> [])
      | None -> [])
  | _ -> []

let formula_at d p =
  let t = the_trans_at d p in
  match t.sym with
  | Pred e -> e
  | Ty_base -> ( match the_trans t.children.(2) with Some { sym = Pred e; _ } -> e | _ -> tt)
  | _ -> raise (Position_error ("no formula at " ^ pos_str p))

(* inter_Syntax: tree intersection of the (singleton) sub-automata *)
let rec syn_equal (d1 : transition) (d2 : transition) =
  d1 == d2
  || d1.sym = d2.sym
     && Array.length d1.children = Array.length d2.children
     && Array.for_all2
          (fun q1 q2 ->
            q1 == q2
            ||
            match (the_trans q1, the_trans q2) with
            | Some a, Some b -> syn_equal a b
            | _ -> false)
          d1.children d2.children

let n_sem_checks = ref 0

(* [eval ~gamma d psi]: does the (unique) run of d satisfy psi?  On failure,
   returns the first failing semantic obligation (used to find conditions). *)
let eval ~(gamma : transition -> (string * sort) list * expr list) (d : transition)
    (psi : constr) : bool * obligation option =
  let g = lazy (gamma d) in
  let sem env p1 p2 =
    let f1 = apply env (formula_at d p1) and f2 = apply env (formula_at d p2) in
    let f2s = simp f2 in
    if f2s = tt || simp f1 = f2s then ()
    else (
      incr n_sem_checks;
      let decls, facts = Lazy.force g in
      let vs = base_info d (drop_last p1) @ base_info d (drop_last p2) @ env.vsorts in
      let decls = decls @ vs in
      let hyps = facts @ env.assums @ [ f1 ] in
      let ob = { o_decls = decls; o_hyps = facts @ env.assums; o_goal = mk_imp f1 f2 } in
      match Smt.valid ~decls hyps f2 with
      | Smt.Valid -> ()
      | Smt.Invalid | Smt.Undecided -> raise (Fail (Some ob))
      | exception Smt.Undeclared x ->
          Printf.eprintf "[hegel] warning: no sort for %s in a check at transition %d\n%!" x
            d.tid;
          raise (Fail (Some ob)))
  in
  let rec go env psi =
    match psi with
    | C_true -> ()
    | C_false -> raise (Fail None)
    | Syn_eq (p1, p2) ->
        if not (syn_equal (the_trans_at d p1) (the_trans_at d p2)) then raise (Fail None)
    | Sem_ent (p1, p2) -> sem env p1 p2
    | C_not c -> if holds env c then raise (Fail None)
    | C_and l -> List.iter (go env) l
    | C_or l -> if not (List.exists (holds env) l) then raise (Fail None)
    | C_subst (th, c) ->
        let s =
          List.map
            (fun (pn, po) ->
              (symbol_name (the_trans_at d po), Var (symbol_name (the_trans_at d pn))))
            th
        in
        go { env with stack = subst s :: env.stack } c
    | C_kinst ([], c) -> go env c
    | C_kinst (mk, c) ->
        let f e = List.fold_left (fun e (p, (ps, b)) -> inst_kappa p ps b e) e mk in
        go { env with stack = f :: env.stack } c
    | C_assume (p, pol, c) ->
        let t = the_trans_at d p in
        let f, vs =
          match t.sym with
          | Ty_base -> (formula_at d p, base_info d p)
          | _ -> (Eq (Var (symbol_name t), BoolLit true), [])
        in
        let f = apply env f in
        let f = if pol then f else mk_not f in
        go { env with assums = f :: env.assums; vsorts = vs @ env.vsorts } c
  and holds env c = try go env c; true with Fail _ -> false in
  try
    go empty_env psi;
    (true, None)
  with Fail ob -> (false, ob)
