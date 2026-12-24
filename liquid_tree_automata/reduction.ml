(* LTA reductions (Sec. 4; Fig. 9 and tech report Fig. 17).

   Prune       A |- Delta ~> Delta'        A |- (delta_i, delta_j) ~>psi_a delta'
     p-trans    a transition delta whose constraint is a conjunction of atoms
                psi_j relating positions p1, p2 has its transitions at p1
                replaced by their reduced forms;
     p-syn-eq   for p1 = p2 the reduced form is the syntactic intersection;
     p-sem-ent  for theta.p1 |= p2 it is the semantic intersection (Eq. 4);
     bottom transitions are then eliminated by normalization (Lta.kill_trans).
   Similarity  A |-sim delta_i <~ delta_j      A |- E ~> E'
     s-trans    delta_i <~ delta_j iff inter_sem^{psi<:}(delta_i |> type,
                delta_j |> type) is not bottom, psi<: = SubType(...);
     s-eq       E ~> E u {(delta_i, delta_j)}.
   Minimization  (A, E) |- Delta ~> Delta'     |- (A, E) ~> (A', E')
     m-trans    for (delta_i, delta_j) in E, the incoming edges of q_j are
                redirected to q_i and delta_j (the supertype) is removed;
     m-lta      transitive closure, after which E is reset to the empty set.

   Because every expression transition here denotes a single (shared) term,
   the transitions at p1 are the single transition of the argument, and p-trans
   reduces delta itself: it survives iff its atoms reduce to non-bottom
   intersections. *)

open Lta

let n_pruned = ref 0
let n_merged = ref 0
let n_sim_checks = ref 0
let sim_timeout_ms = ref 20

(* p-trans (+ p-syn-eq / p-sem-ent + normalization) for one transition.
   Returns whether it survives, and the failing obligation otherwise. *)
let prune_transition a ~gamma (d : transition) : bool * Satisfy.obligation option =
  match d.status with
  | Holds -> (true, None)
  | Bottom -> (false, None)
  | Unchecked ->
      Smt.tag := "prune";
      let ok, ob = Satisfy.eval ~gamma d d.psi in
      if ok then (
        d.status <- Holds;
        (true, None))
      else (
        d.status <- Bottom;
        incr n_pruned;
        kill_trans a d;
        (false, ob))

(* s-trans:  A |-sim delta_i <~ delta_j  for the expression states q_i, q_j
   whose types (possibly selfified) are t_i, t_j. *)
let similar a ~gamma ~scope (qi, ti) (qj, tj) : bool =
  incr n_sim_checks;
  if Rtype.shape ti <> Rtype.shape tj then false
  else
    let p = Construction.sim_pair a ~scope qi ti qj tj in
    Smt.tag := "sim";
    (* Similarity is an optimization: an undecided check means "not similar",
       so its queries get a short timeout *)
    Smt.query_timeout := Some !sim_timeout_ms;
    let r =
      try fst (Satisfy.eval ~gamma p p.psi)
      with e ->
        Smt.query_timeout := None;
        raise e
    in
    Smt.query_timeout := None;
    r

(* m-trans for the pair (keep, drop) in E *)
let m_trans a (keep : transition) (drop : transition) =
  if keep.t_alive && drop.t_alive && keep != drop then (
    let qk = keep.target and qd = drop.target in
    let users = List.filter (fun u -> u.t_alive) qd.users in
    List.iter
      (fun u ->
        Array.iteri (fun i c -> if c == qd then u.children.(i) <- qk) u.children;
        qk.users <- u :: qk.users;
        Construction.reinfer a u)
      users;
    qd.users <- [];
    incr n_merged;
    kill_trans a drop)

(* m-lta: apply m-trans for every pair of E (in order), then reset E *)
let minimize a (e : (transition * transition) list) =
  List.iter (fun (keep, drop) -> m_trans a keep drop) e;
  []
