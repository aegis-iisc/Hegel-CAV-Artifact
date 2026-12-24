(* The relation R(A, Gamma) between an LTA and a typing environment
   (tech report, Fig. 20), with its two auxiliary relations

     R_Q(q, Gamma)       environment built from the sub-automaton rooted at q
     R_Delta(delta, G)   environment built from a transition

   RQ-Var / RQ-Const bind a variable or constant to the denotation of its type
   state; R_Delta-GEN takes the union of the environments of the incoming
   states and binds the transition's fresh variable v_delta to its type;
   RQ-GEN takes unions over the transitions of a state; R-EMPTY, R-FINAL and
   R-TERM build the environment of the whole automaton from its final and
   terminal states.

   The logical interpretation [[Gamma]] used by the semantic checks maps each
   base binding x : {v : t | phi} to the fact phi[x/v] (function bindings
   contribute no first-order fact). *)

open Lta

type binding = { name : string; ty : Rtype.t }

let type_state_schema a (q : state) = Hashtbl.find_opt a.type_of q.sid

let expr_type a (d : transition) : Rtype.t option =
  match d.sym with
  | E_var _ | E_const _ | E_app | E_if -> (
      match type_state_schema a d.children.(0) with Some s -> Some s.Rtype.ty | None -> None)
  | _ -> None

let is_expr_state (q : state) = q.kind = Expr_state

(* R_Q and R_Delta, collecting bindings into [acc] (deduplicated by [seen]) *)
let rec r_q a seen acc (q : state) =
  List.fold_left (fun acc d -> r_delta a seen acc d) acc (live_trans q)

and r_delta a seen acc (d : transition) =
  if Hashtbl.mem seen d.tid then acc
  else (
    Hashtbl.add seen d.tid ();
    match d.sym with
    | E_var x | E_const x -> (
        (* RQ-Var, RQ-Const *)
        match expr_type a d with Some ty -> { name = x; ty } :: acc | None -> acc)
    | E_app | E_if ->
        (* R_Delta-GEN: union of the incoming environments, plus v_delta *)
        let acc =
          Array.fold_left
            (fun acc q -> if is_expr_state q then r_q a seen acc q else acc)
            acc d.children
        in
        (match expr_type a d with Some ty -> { name = d.bvar; ty } :: acc | None -> acc)
    | Goal | Sim ->
        Array.fold_left
          (fun acc q -> if is_expr_state q then r_q a seen acc q else acc)
          acc d.children
    | _ -> acc)

let env_of_states a (roots : state list) : binding list =
  let seen = Hashtbl.create 64 in
  List.rev (List.fold_left (fun acc q -> r_q a seen acc q) [] roots)

let env_of_trans a (d : transition) : binding list =
  let seen = Hashtbl.create 64 in
  List.rev (r_delta a seen [] d)

(* R-EMPTY / R-FINAL / R-TERM: the environment of the whole automaton *)
let env_of_automaton a : binding list =
  let seen = Hashtbl.create 256 in
  let acc = List.fold_left (fun acc q -> r_q a seen acc q) [] a.finals in
  let acc =
    Hashtbl.fold
      (fun _ q acc ->
        if q.alive && q.kind = Expr_state && List.for_all (fun u -> not u.t_alive) q.users
        then r_q a seen acc q
        else acc)
      a.states acc
  in
  List.rev acc

(* [[Gamma]] : sorts of the program variables and first-order facts *)
let interpret (bs : binding list) : (string * Logic.sort) list * Logic.expr list =
  List.fold_left
    (fun (decls, facts) b ->
      match b.ty with
      | Rtype.Base (v, bt, phi) ->
          ( (b.name, Rtype.sort_of bt) :: decls,
            let f = Logic.rename v b.name phi in
            if f = Logic.tt then facts else f :: facts )
      | Rtype.Arrow _ -> (decls, facts))
    ([], []) bs
  |> fun (d, f) -> (List.rev d, List.rev f)
