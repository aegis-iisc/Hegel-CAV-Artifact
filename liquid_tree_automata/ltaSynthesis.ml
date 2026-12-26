(* Synthesis with Liquid Tree Automata: Algorithm 1 (Sec. 3.1).

     LTASynthesize(<F, phi = (x_i : tau_i) -> {v : t | phi}, k>)
       (1) A0 <- WF(F, A_bot); E <- {}
       (2) if Q^ = NEmpty(A0) then
       (3)    return (A0, U_{q in Q^} [[A_q]])
       (4) return Enumerate(A0, phi, k)

     Enumerate(<F, A, phi, k>)
       (5)  if depth(A) < k then
       (6)     A <- Transition(F, A)
       (7)     A <- Prune(A)
       (8)     E <- Similarity(A, E)
       (9)     (A_min, E) <- Minimize(A, E)
       (10)    if Q^ = NEmpty(A_min) then
       (11)       return (A_min, U_{q in Q^} [[A_q]])
       (12)    Enumerate(A_min, phi, k)
            else
       (13)    return bottom

   Implementation notes (where the paper leaves the operational details open):

   - Terms are A-normal: every app/if transition has a unique binding variable
     v_delta (Sec. 10.5, rule R_Delta-GEN).  Applications are curried (e-app is
     unary), which gives partial applications for higher-order arguments.

   - k bounds the size of terms (Sec. 3.1, "a bound on the size of the terms
     k"): the number of library calls of the ANF term, a shared call counted
     once, a partial application passed as an argument counting as one call.
     Iteration n of Enumerate (Transition) creates the terms of size exactly n.

   - States denote sets of terms.  Similarity and Minimize are applied to each
     new saturated transition as it is created: if a visible transition of the
     same base type has a type that is a subtype of the new one, m-trans
     removes the new transition (the supertype); when the two types are
     equivalent the new transition is kept as an alternative of the existing
     state.  Candidates come from an index by (base type, query arguments
     used), smallest terms first, at most sim_cap of them.  Terms of size k
     are never arguments, so they are not compared.  Query arguments have the
     selfified type of T-Var and are never removed.

   - Prune applies p-trans eagerly to each new transition (the order in which
     the rules of Fig. 9 are applied is not fixed); it also removes
     unreachable transitions: heads whose result type cannot reach the query's
     result type within the remaining size.  Pruned pairs are memoized, as in
     the termination argument of Sec. 10.10.

   - NEmpty is checked for each new term of the query's base type as soon as
     it is created (Algorithm 1 does not fix the order in which the terms of an
     iteration are inspected).

   - Variable scoping (Sec. 10.5): the branches of a conditional are
     sub-automata built in a scope whose environment contains the branch
     condition (rule T-If: Gamma, phi |- e_t).  Rule e-if is applied to a
     boolean state q_b when the condition decides an obligation that failed in
     the enclosing scope (a precondition that p-sem-ent could not establish,
     or the part of the goal a candidate misses); the two branch scopes are
     created and re-run the iterations done so far; the if transition is added
     once both branches have a solution.  Conditionals are synthesized in tail
     position, with a bounded nesting explored by iterative deepening. *)

open Lta
open Logic
module IS = Set.Make (Int)

type config = {
  k : int;  (* bound on the size of terms (number of library calls) *)
  max_if : int;  (* maximal nesting of conditionals *)
  splits : int;  (* conditions tried per scope and level *)
  prune : bool;  (* line 7 *)
  similarity : bool;  (* lines 8-9 *)
  sim_cap : int;  (* candidates compared per new transition *)
  timeout : float;  (* seconds *)
  iterative_if : bool;
  goal_directed : bool;  (* measure abstraction, see abstraction.ml (not in the paper) *)
  verbose : int;
}

let default_config =
  {
    k = 5;
    max_if = 4;
    splits = 2;
    prune = true;
    similarity = true;
    sim_cap = 10;
    timeout = 180.;
    iterative_if = true;
    goal_directed = true;
    verbose = 0;
  }

exception Timeout

type memo = M_valid of state | M_failed

type scope = {
  id : int;
  parent : scope option;
  cond : (state * bool) option;  (* branch condition and polarity *)
  nest : int;
  mutable own : state list;  (* expression states created in this scope *)
  memo : (int * int, memo) Hashtbl.t;  (* (q_f, q_a) -> e-app result *)
  mutable blocked : (Satisfy.obligation * int) list;  (* failed obligations, depth *)
  mutable demands : (Satisfy.obligation * expr * expr) list;
      (* conjuncts c of failed obligations f1 => c, kept across levels *)
  demand_keys : (string, unit) Hashtbl.t;
  mutable splits : (state * scope * scope) list;
  tried : (int, unit) Hashtbl.t;  (* conditions already split on *)
  checked : (int, unit) Hashtbl.t;  (* goal candidates checked here *)
  mutable solution : state option;
  mutable fresh : transition list;  (* saturated transitions of this level *)
  buckets : (string, state Queue.t) Hashtbl.t;
      (* similarity candidates: states by (base type, query arguments used) *)
}

type ctx = {
  cfg : config;
  max_if_now : int;
  spec : SpecFront.spec;
  a : automaton;
  params : (string * Rtype.t) list;
  goal_ty : Rtype.t;
  goal_bt : Rtype.btype;
  q_goal_ty : state;
  q_final : state;
  root : scope;
  mutable scopes : scope list;
  scope_tbl : (int, scope) Hashtbl.t;
  mutable rigid : state list;
  dist : (Rtype.btype, int) Hashtbl.t;
  darg : (Rtype.btype, int) Hashtbl.t;
  prod : (Rtype.btype, int) Hashtbl.t;
  deadline : float;
  mutable level : int;
  rdeps : (int, SS.t) Hashtbl.t;
  cs : (int, IS.t) Hashtbl.t;  (* expression state -> the calls of its term *)
  alts : (int, transition list) Hashtbl.t;  (* equivalent alternatives of a state *)
  (* goal-directed search (not in the paper) *)
  gd : bool;  (* active: goal_directed and no conditionals in this round *)
  av : (string, Abstraction.aval) Hashtbl.t;  (* symbol name -> abstract value *)
  mutable goal_av : Abstraction.aval;
  mutable pre : expr list;  (* the query's precondition *)
  mutable pre_decls : (string * sort) list;
  mutable inputs : SS.t;
  tmemo : (string, (Rtype.btype * Abstraction.aval) option) Hashtbl.t;  (* transfers *)
  smemo : (string, bool) Hashtbl.t;  (* one-step reachability *)
  mutable leaves : state list;  (* base-typed inputs and constants: free arguments *)
  mutable heads : state list;
  mutable cquals : SS.t;  (* content qualifiers q : t -> int -> int *)
  mutable probes : Abstraction.lin list;  (* probe positions for contents *)
  elem_memo : (string, Abstraction.lin option) Hashtbl.t;
}

exception Found of state

let log ctx n fmt =
  Printf.ksprintf (fun s -> if ctx.cfg.verbose >= n then prerr_endline s) fmt

let check_deadline ctx = if Unix.gettimeofday () > ctx.deadline then raise Timeout

(* ------------------------------------------------------------------------ *)
(* helpers *)

let schema ctx q =
  match the_trans q with
  | Some d -> Construction.schema_of_expr ctx.a d
  | None -> raise Not_found

let ty_of ctx q = (schema ctx q).Rtype.ty
let depth_of q = match the_trans q with Some d -> d.depth | None -> max_int

let is_partial ctx q =
  match the_trans q with
  | Some ({ sym = E_app; _ } as d) ->
      not (Rtype.is_base (Construction.schema_of_expr ctx.a d).Rtype.ty)
  | _ -> false

(* Size of terms (Sec. 3.1: "a bound on the size of the terms k").  The calls
   of a term are the application nodes of its ANF DAG: cs(q) for a saturated
   application contains q itself; a partial application becomes a call when it
   is passed as an argument. *)
let cs_of ctx q = Option.value ~default:IS.empty (Hashtbl.find_opt ctx.cs q.sid)
let as_arg ctx q = if is_partial ctx q then IS.add q.sid (cs_of ctx q) else cs_of ctx q
let eff_depth ctx q = IS.cardinal (as_arg ctx q)

let base_bt ctx q =
  match the_trans q with
  | Some d -> (
      match (Construction.schema_of_expr ctx.a d).Rtype.ty with
      | Rtype.Base (_, b, _) -> Some b
      | Rtype.Arrow _ -> None)
  | None -> None

let rec rdeps ctx (d : transition) =
  match Hashtbl.find_opt ctx.rdeps d.tid with
  | Some s -> s
  | None ->
      let s =
        match d.sym with
        | E_var x when d.rigid -> SS.singleton x
        | E_app | E_if ->
            Array.fold_left
              (fun acc q ->
                if q.kind = Expr_state then
                  match the_trans q with Some c -> SS.union acc (rdeps ctx c) | None -> acc
                else acc)
              SS.empty d.children
        | _ -> SS.empty
      in
      Hashtbl.replace ctx.rdeps d.tid s;
      s

(* Similarity candidates are indexed by base type, the query arguments the
   term uses and, with goal-directed search, its abstract value (measures and
   elements): a term whose abstract value differs from another's is not its
   subtype, and equivalent terms share a bucket. *)
let bucket_sep = "@@"

let bucket_key ctx q d =
  match base_bt ctx q with
  | Some bt ->
      let av =
        if ctx.cfg.goal_directed then
          match Hashtbl.find_opt ctx.av (symbol_name d) with
          | Some a -> Abstraction.aval_str a
          | None -> ""
        else ""
      in
      Some
        (Rtype.bt_str bt ^ "|" ^ String.concat "," (SS.elements (rdeps ctx d)) ^ bucket_sep ^ av)
  | None -> None

let register ctx s q =
  match the_trans q with
  | Some d -> (
      match bucket_key ctx q d with
      | Some k ->
          let b =
            match Hashtbl.find_opt s.buckets k with
            | Some b -> b
            | None ->
                let b = Queue.create () in
                Hashtbl.replace s.buckets k b;
                b
          in
          Queue.push q b
      | None -> ())
  | None -> ()

let rec visible_acc s acc =
  let acc = List.rev_append (List.filter (fun q -> q.alive) s.own) acc in
  match s.parent with Some p -> visible_acc p acc | None -> acc

let visible s = visible_acc s []

let rec path_conds s =
  match (s.parent, s.cond) with Some p, Some c -> c :: path_conds p | _ -> []

(* The environment of a check: R(A, Gamma) restricted to the sub-automaton of
   the transition, the query arguments, and the conditions of the scope. *)
let rec gamma ?(self = false) ctx (s : scope) (d : transition) =
  Prof.time "gamma" (fun () -> gamma_ ~self ctx s d)

and gamma_ ~self ctx (s : scope) (d : transition) =
  let seen = Hashtbl.create 64 in
  (* the constraint of delta is checked in the environment of its incoming
     states (R_Delta-GEN without delta's own binding v_delta, whose type is
     only justified once the constraint holds) *)
  let acc =
    match d.sym with
    | (E_app | E_if) when not self ->
        Array.fold_left
          (fun acc q -> if q.kind = Expr_state then GammaRel.r_q ctx.a seen acc q else acc)
          [] d.children
    | _ -> GammaRel.r_delta ctx.a seen [] d
  in
  let conds = path_conds s in
  let acc =
    List.fold_left (fun acc q -> GammaRel.r_q ctx.a seen acc q) acc
      (ctx.rigid @ List.map fst conds)
  in
  let decls, facts = GammaRel.interpret (List.rev acc) in
  let cfacts =
    List.filter_map
      (fun (qb, pol) ->
        match the_trans qb with Some db -> Some (Eq (Var db.bvar, BoolLit pol)) | None -> None)
      conds
  in
  (decls, facts @ cfacts)

let scope_of ctx id = Hashtbl.find ctx.scope_tbl id
let gamma_d ctx (d : transition) = gamma ctx (scope_of ctx d.target.scope) d

let scope_counter = ref 0

let new_scope ctx parent cond =
  incr scope_counter;
  let s =
    {
      id = !scope_counter;
      parent;
      cond;
      nest = (match parent with Some p -> p.nest + 1 | None -> 0);
      own = [];
      memo = Hashtbl.create 256;
      blocked = [];
      demands = [];
      demand_keys = Hashtbl.create 16;
      splits = [];
      tried = Hashtbl.create 8;
      checked = Hashtbl.create 64;
      solution = None;
      fresh = [];
      buckets = Hashtbl.create 64;
    }
  in
  Hashtbl.replace ctx.scope_tbl s.id s;
  ctx.scopes <- ctx.scopes @ [ s ];
  s

(* ------------------------------------------------------------------------ *)
(* Irrelevant code (part of Prune): a term is irrelevant when no solution of
   size <= k can use it.  Costs computed once from the library, all lower
   bounds on numbers of calls:

     prod(t)      calls needed to build a value of base type t from the query
                  arguments and constants (0 for a leaf type);
     dist_arg(t)  calls needed to turn a term of type t, used as an argument,
                  into a value of the query's result type: over the functions
                  f with a parameter of type t,
                    1 + (cost of f's other arguments) + dist(result of f),
                  where another argument of type p costs 0 when p = t (it may
                  be the same term) and min(1, prod(p)) otherwise (it may be
                  built from the term with one call);
     dist(t)      0 for the query's result type (and for bool while
                  conditionals are allowed), dist_arg(t) otherwise.

   A head whose result type is r is expanded at size n only if
   n + dist(r) <= k (a functional parameter whose result type is r makes such
   heads relevant too); a term of size s and type t is offered as an argument
   (and compared by Similarity) only if s + dist_arg(t) <= k.  Booleans stay
   relevant as conditions while conditionals are allowed. *)

let inf = max_int / 4
let cost tbl b = Option.value ~default:inf (Hashtbl.find_opt tbl b)

let compute_dist ctx (leaves : Rtype.btype list) (tys : Rtype.t list) =
  let prod = ctx.prod and dist = ctx.dist and darg = ctx.darg in
  List.iter (fun b -> Hashtbl.replace prod b 0) leaves;
  let rec params = function
    | Rtype.Arrow (_, Rtype.Base (_, b, _), r) -> `B b :: params r
    | Rtype.Arrow (_, a, r) -> `F (Rtype.result_btype a) :: params r
    | Rtype.Base _ -> []
  in
  let fns =
    List.filter_map
      (fun ty ->
        match ty with Rtype.Arrow _ -> Some (params ty, Rtype.result_btype ty) | _ -> None)
      tys
  in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun (ps, r) ->
        let c =
          List.fold_left
            (fun acc p -> match p with `B b -> min inf (acc + cost prod b) | `F _ -> acc)
            1 ps
        in
        if c < cost prod r then (
          Hashtbl.replace prod r c;
          changed := true))
      fns
  done;
  Hashtbl.replace dist ctx.goal_bt 0;
  (* with conditionals, a boolean term may be used as a condition (e-if) *)
  if ctx.max_if_now > 0 then Hashtbl.replace dist Rtype.BBool 0;
  let other bt = function `F _ -> 0 | `B b -> if b = bt then 0 else min 1 (cost prod b) in
  changed := true;
  while !changed do
    changed := false;
    List.iter
      (fun (ps, r) ->
        let dr = cost dist r in
        if dr < inf then
          List.iteri
            (fun i p ->
              let bt = match p with `B b | `F b -> b in
              let others =
                List.fold_left ( + ) 0 (List.mapi (fun j p' -> if j = i then 0 else other bt p') ps)
              in
              let c = 1 + others + dr in
              (match p with
              | `B _ when c < cost darg bt ->
                  Hashtbl.replace darg bt c;
                  changed := true
              | _ -> ());
              if c < cost dist bt then (
                Hashtbl.replace dist bt c;
                changed := true))
            ps)
      fns
  done

let relevant ctx (bt : Rtype.btype) d =
  (not ctx.cfg.prune)
  || cost ctx.dist bt <= ctx.cfg.k - d
  || (bt = Rtype.BBool && ctx.max_if_now > 0 && d < ctx.cfg.k)

(* a term of size s and base type bt may be an argument of a solution *)
let useful_arg ctx (bt : Rtype.btype) s =
  (not ctx.cfg.prune)
  || cost ctx.darg bt <= ctx.cfg.k - s
  || (bt = Rtype.BBool && ctx.max_if_now > 0 && s < ctx.cfg.k)

let useful ctx q =
  match base_bt ctx q with Some bt -> useful_arg ctx bt (eff_depth ctx q) | None -> true

let n_irrelevant = ref 0

(* ------------------------------------------------------------------------ *)
(* Line (1): WF(F, A_bot).  Type sub-automata for the library and the query
   (wf-prim, wf-pred, wf-var, wf-base, wf-arrow, WF-ABS-Q), e-var / e-const
   transitions for the components and the query arguments, and the final
   state q_goal of rule Q-goal. *)

let wf ctx =
  List.iter
    (fun (c : SpecFront.component) ->
      let const = Rtype.is_base c.SpecFront.schema.Rtype.ty in
      let d =
        Construction.e_var ctx.a ~scope:ctx.root.id ~rigid:false ~const c.SpecFront.cname
          c.SpecFront.schema
      in
      ctx.root.own <- d.target :: ctx.root.own;
      register ctx ctx.root d.target)
    ctx.spec.SpecFront.components;
  List.iter
    (fun (x, t) ->
      (* T-Var: a query argument has the selfified type {v : b | phi /\ v = x} *)
      let d =
        Construction.e_var ctx.a ~scope:ctx.root.id ~rigid:true ~const:false x
          (Rtype.mono (Rtype.selfify x t))
      in
      ctx.rigid <- ctx.rigid @ [ d.target ];
      ctx.root.own <- d.target :: ctx.root.own;
      register ctx ctx.root d.target)
    ctx.params

(* ------------------------------------------------------------------------ *)
(* e-app for one pair (q_f, q_a), memoized per scope, with Prune (7) applied
   to the new transition. *)

let lookup_memo s key =
  let rec go sc =
    match Hashtbl.find_opt sc.memo key with
    | Some (M_valid q) -> if q.alive then `Valid q else `Skip
    | Some M_failed when sc == s -> `Skip
    | _ -> ( match sc.parent with Some p -> go p | None -> `New)
  in
  go s

let app ctx s qf qa : (state * bool) option =
  let key = (qf.sid, qa.sid) in
  match lookup_memo s key with
  | `Valid q -> Some (q, false)
  | `Skip -> None
  | `New -> (
      match Prof.time "e_app" (fun () -> Construction.e_app ctx.a ~scope:s.id qf qa) with
      | None ->
          Hashtbl.replace s.memo key M_failed;
          None
      | Some d ->
          d.level <- ctx.level;
          let base = Rtype.is_base (Construction.schema_of_expr ctx.a d).Rtype.ty in
          let calls = IS.union (cs_of ctx qf) (as_arg ctx qa) in
          let calls = if base then IS.add d.target.sid calls else calls in
          Hashtbl.replace ctx.cs d.target.sid calls;
          d.depth <- IS.cardinal calls;
          s.own <- d.target :: s.own;
          if ctx.cfg.prune then (
            let ok, ob =
              Prof.time "prune" (fun () -> Reduction.prune_transition ctx.a ~gamma:(gamma ctx s) d)
            in
            if ok then (
              Hashtbl.replace s.memo key (M_valid d.target);
              Some (d.target, true))
            else (
              Hashtbl.replace s.memo key M_failed;
              (match ob with
              | Some ob when ctx.max_if_now > s.nest -> s.blocked <- (ob, d.depth) :: s.blocked
              | _ -> ());
              None))
          else (
            Hashtbl.replace s.memo key (M_valid d.target);
            Some (d.target, true)))

let shape_key ctx q =
  match the_trans q with
  | Some ({ sym = E_var _ | E_const _ | E_app; _ } as d) ->
      let s = Construction.schema_of_expr ctx.a d in
      if s.Rtype.kparams <> [] then None else Some (Rtype.shape_str (Rtype.shape s.Rtype.ty))
  | _ -> None

let is_head ctx q =
  match the_trans q with
  | Some ({ sym = E_var _; _ } as d) ->
      not (Rtype.is_base (Construction.schema_of_expr ctx.a d).Rtype.ty)
  | _ -> false

(* ------------------------------------------------------------------------ *)
(* Goal-directed search (not in the paper; abstraction.ml).  Every base-typed
   term gets an abstract value (its measures as affine expressions over the
   inputs).  With r = k - n calls left after a term of size n:

     r = 0   the term must be a solution: its abstract value must be
             compatible with the goal's.  Goal checks of incompatible terms
             are skipped, and at size k incompatible terms are not built.
     r = 1   one more call must reach the goal.  Its arguments other than the
             term have no call of their own outside the term: they are inputs,
             constants or subterms of the term (a base application's calls
             contain itself), or functional arguments (not enumerated:
             assumed available).  A term of size k - 1 is built only if such a
             call, applied abstractly, is compatible with the goal.

   Both are necessary conditions (see abstraction.ml), so the search stays
   complete for the bound k.  Active only in rounds without conditionals: in a
   branch the path condition strengthens Pre, and failed goal checks are the
   demands for conditionals. *)

let n_gd_goal = ref 0  (* goal checks skipped *)
let n_gd_prune0 = ref 0  (* terms of size k not built *)
let n_gd_prune1 = ref 0  (* terms of size k - 1 not built *)
let n_gd_sim = ref 0  (* similarity candidates not compared *)

module A = Abstraction

type aarg = St of state | Av of A.aval | Ho

let av_of ctx q =
  match the_trans q with Some d -> Hashtbl.find_opt ctx.av (symbol_name d) | None -> None

let is_rigid q = match the_trans q with Some d -> d.rigid | None -> false

let arg_key ctx = function
  | St q when is_rigid q -> "in:" ^ (match the_trans q with Some d -> d.bvar | None -> "?")
  | St q -> ( match av_of ctx q with Some a -> "A:" ^ A.aval_str a | None -> "T")
  | Av a -> "A:" ^ A.aval_str a
  | Ho -> "ho"

let resolve ctx extra w m =
  match List.assoc_opt w extra with
  | Some a -> A.SM.find_opt m a
  | None -> ( match Hashtbl.find_opt ctx.av w with Some a -> A.SM.find_opt m a | None -> None)

(* the abstract result of head h applied to args (memoized on the head and
   the arguments' abstract values) *)
let transfer ctx (h : state) (args : aarg list) : (Rtype.btype * A.aval) option =
  let hname = match the_trans h with Some d -> symbol_name d | None -> "?" in
  let key = hname ^ "(" ^ String.concat "," (List.map (arg_key ctx) args) ^ ")" in
  match Hashtbl.find_opt ctx.tmemo key with
  | Some r -> r
  | None ->
      let r =
        let rec walk ty args i extra =
          match (ty, args) with
          | Rtype.Arrow (x, _, r), a :: rest ->
              let name, extra =
                match a with
                | St q when is_rigid q ->
                    ((match the_trans q with Some d -> d.bvar | None -> "?"), extra)
                | St q ->
                    let n = "@a" ^ string_of_int i in
                    (n, (n, Option.value ~default:A.top (av_of ctx q)) :: extra)
                | Av av ->
                    let n = "@a" ^ string_of_int i in
                    (n, (n, av) :: extra)
                | Ho -> ("@ho" ^ string_of_int i, extra)
              in
              walk (Rtype.subst_t [ (x, Var name) ] r) rest (i + 1) extra
          | Rtype.Base (v, bt, phi), [] ->
              Some (bt, A.extract (A.mk_env ~vv:v ~resolve:(resolve ctx extra) ~inputs:ctx.inputs ()) phi)
          | _ -> None
        in
        walk (schema ctx h).Rtype.ty args 0 []
      in
      Hashtbl.replace ctx.tmemo key r;
      r

let rec spine_of q acc =
  match the_trans q with
  | Some ({ sym = E_app; _ } as d) -> spine_of d.children.(1) (d.children.(2) :: acc)
  | _ -> (q, acc)

(* The result refinement of head h applied to the states args, with the
   formals replaced by placeholders @a<i> (the inputs keep their names). *)
let head_phi ctx (h : state) (args : state list) =
  let rec walk ty args i extra argmap =
    match (ty, args) with
    | Rtype.Arrow (x, _, r), q :: rest ->
        let name, extra, argmap =
          if is_rigid q then ((match the_trans q with Some d -> d.bvar | None -> "?"), extra, argmap)
          else
            let n = "@a" ^ string_of_int i in
            (n, (n, Option.value ~default:A.top (av_of ctx q)) :: extra, (n, q) :: argmap)
        in
        walk (Rtype.subst_t [ (x, Var name) ] r) rest (i + 1) extra argmap
    | Rtype.Base (v, bt, phi), [] -> Some (v, bt, phi, extra, argmap)
    | _ -> None
  in
  walk (schema ctx h).Rtype.ty args 0 [] []

let opaque_elem ctx q w (p : A.lin) =
  let name = q ^ "(" ^ w ^ "," ^ A.lin_str p ^ ")" in
  if not (Hashtbl.mem A.atom_expr name) then Hashtbl.replace A.atom_expr name (App (q, [ Var w; A.lin_expr p ]));
  ignore ctx;
  A.latom name

(* q(t, p): the element at position p of the term of state st *)
let rec elem_state ctx (st : state) q (p : A.lin) : A.lin option =
  let key = string_of_int st.sid ^ "|" ^ q ^ "|" ^ A.lin_str p in
  match Hashtbl.find_opt ctx.elem_memo key with
  | Some r -> r
  | None ->
      let r =
        match the_trans st with
        | Some d when d.rigid -> Some (opaque_elem ctx q d.bvar p)
        | Some { sym = E_app; _ } ->
            let h, args = spine_of st [] in
            elem_app ctx h args (av_of ctx st) q p
        | Some { sym = E_var _ | E_const _; _ } -> (
            match (schema ctx st).Rtype.ty with
            | Rtype.Base (v, _, phi) ->
                A.clause_elem (content_env ctx v [] [] (av_of ctx st)) ~decls:ctx.pre_decls ~pre:ctx.pre phi q p
            | _ -> None)
        | _ -> None
      in
      Hashtbl.replace ctx.elem_memo key r;
      r

and elem_app ctx h args self q p =
  match head_phi ctx h args with
  | Some (v, _, phi, extra, argmap) ->
      A.clause_elem (content_env ctx v extra argmap self) ~decls:ctx.pre_decls ~pre:ctx.pre phi q p
  | None -> None

and content_env ctx v extra argmap (self : A.aval option) =
  A.mk_env ~cquals:ctx.cquals
    ~elem:(fun w q p -> match List.assoc_opt w argmap with Some st -> elem_state ctx st q p | None -> None)
    ~self_val:(fun m -> match self with Some a -> A.SM.find_opt m a | None -> None)
    ~vv:v ~resolve:(resolve ctx extra) ~inputs:ctx.inputs ()

(* probe positions of a term with abstract value a: the global probes and
   its last position *)
let probes_of ctx (a : A.aval) =
  let last =
    A.SM.fold
      (fun m l acc -> if m <> A.value_m && not (String.contains m '@') then A.lsub l (A.lconst 1) :: acc else acc)
      a []
  in
  List.sort_uniq compare (ctx.probes @ last)

(* add the elements at the probes to the abstract value of a list term *)
let with_probes ctx (a : A.aval) (elem : string -> A.lin -> A.lin option) =
  SS.fold
    (fun q acc ->
      List.fold_left
        (fun acc p ->
          let m = A.content_m q p in
          if A.SM.mem m acc then acc else match elem q p with Some l -> A.SM.add m l acc | None -> acc)
        acc (probes_of ctx a))
    ctx.cquals a

let has_content ctx bt =
  let so = Rtype.sort_of bt in
  List.exists
    (fun (q, args, _) -> SS.mem q ctx.cquals && match args with s :: _ -> s = so | [] -> false)
    ctx.spec.SpecFront.quals

(* the abstract value of a new base-typed application, with elements *)
let set_av ctx (d : transition) =
  if ctx.cfg.goal_directed && d.sym = E_app then
    let h, args = spine_of d.target [] in
    match head_phi ctx h args with
    | Some (v, bt, phi, extra, argmap) ->
        let base = A.extract (content_env ctx v extra argmap None) phi in
        let a =
          if has_content ctx bt then
            with_probes ctx base (fun q p ->
                A.clause_elem (content_env ctx v extra argmap (Some base)) ~decls:ctx.pre_decls
                  ~pre:ctx.pre phi q p)
          else base
        in
        Hashtbl.replace ctx.av d.bvar a
    | None -> ()

let goal_ok ctx bt a = bt = ctx.goal_bt && A.compatible ~decls:ctx.pre_decls ~pre:ctx.pre a ctx.goal_av

(* r = 1: one call, with the term among its arguments and the other base
   arguments drawn from [free], reaches the goal *)
let one_step ctx bt (a : A.aval) (free : state list) =
  let keyed =
    List.sort_uniq compare
      (List.filter_map
         (fun q -> match base_bt ctx q with Some b -> Some (Rtype.bt_str b, arg_key ctx (St q), q) | None -> None)
         free)
  in
  (* one representative per (type, key) *)
  let reps = Hashtbl.create 16 in
  List.iter (fun (b, k, q) -> if not (Hashtbl.mem reps (b, k)) then Hashtbl.replace reps (b, k) q) keyed;
  let reps = Hashtbl.fold (fun (b, k) q acc -> (b, k, q) :: acc) reps [] in
  let key =
    Rtype.bt_str bt ^ "|" ^ A.aval_str a ^ "|"
    ^ String.concat "," (List.sort compare (List.map (fun (b, k, _) -> b ^ ":" ^ k) reps))
  in
  match Hashtbl.find_opt ctx.smemo key with
  | Some r -> r
  | None ->
      let cands pb =
        List.filter_map (fun (b, _, q) -> if b = Rtype.bt_str pb then Some q else None) reps
      in
      let try_head h =
        let rec go ty args used =
          match ty with
          | Rtype.Arrow (_, Rtype.Base (_, pb, _), r) ->
              (pb = bt && go r (Av a :: args) true)
              || List.exists (fun q -> go r (St q :: args) used) (cands pb)
          | Rtype.Arrow (_, _, r) -> go r (Ho :: args) used
          | Rtype.Base _ -> (
              used
              &&
              match transfer ctx h (List.rev args) with
              | Some (rb, ra) -> goal_ok ctx rb ra
              | None -> true)
        in
        go (schema ctx h).Rtype.ty [] false
      in
      let r = List.exists try_head ctx.heads in
      Hashtbl.replace ctx.smemo key r;
      r

(* should the application h args (of size n, with calls [calls]) be built? *)
let gd_keep ctx n (h : state) (args : state list) (calls : IS.t) =
  let r = ctx.cfg.k - n in
  if (not ctx.gd) || r > 1 then true
  else
    match transfer ctx h (List.map (fun q -> St q) args) with
    | None -> true
    | Some (bt, a) ->
        if goal_ok ctx bt a then true
        else if r = 0 then (
          incr n_gd_prune0;
          false)
        else
          let free =
            ctx.leaves
            @ List.filter_map
                (fun sid ->
                  match Hashtbl.find_opt ctx.a.states sid with
                  | Some q when q.alive -> Some q
                  | _ -> None)
                (IS.elements calls)
          in
          if one_step ctx bt a free then true
          else (
            incr n_gd_prune1;
            false)

(* abstract values of the inputs and constants, the goal, and Pre *)
let gd_setup ctx =
  if ctx.cfg.goal_directed then (
    A.reset ();
    let measures b =
      let so = Rtype.sort_of b in
      List.filter_map
        (fun (q, args, r) -> if args = [ so ] && r = SInt then Some q else None)
        ctx.spec.SpecFront.quals
    in
    ctx.cquals <-
      SS.of_list
        (List.filter_map
           (fun (q, args, r) ->
             match args with [ s; SInt ] when r = SInt && s <> SInt -> Some q | _ -> None)
           ctx.spec.SpecFront.quals);
    ctx.inputs <- SS.of_list (List.map fst ctx.params);
    List.iter
      (fun (x, t) ->
        match t with
        | Rtype.Base (v, b, phi) ->
            ctx.pre <- ctx.pre @ [ rename v x phi ];
            ctx.pre_decls <- (x, Rtype.sort_of b) :: ctx.pre_decls;
            let av =
              if b = Rtype.BInt then (
                Hashtbl.replace A.atom_expr x (Var x);
                A.SM.singleton A.value_m (A.latom x))
              else
                List.fold_left
                  (fun acc m ->
                    let atom = m ^ "(" ^ x ^ ")" in
                    Hashtbl.replace A.atom_expr atom (App (m, [ Var x ]));
                    A.SM.add m (A.latom atom) acc)
                  A.top (measures b)
            in
            Hashtbl.replace ctx.av x av
        | Rtype.Arrow _ -> ())
      ctx.params;
    (* probes: position 0, the int inputs, and the ground positions of the goal *)
    let goal_env v = A.mk_env ~cquals:ctx.cquals ~vv:v ~resolve:(resolve ctx []) ~inputs:ctx.inputs () in
    (match ctx.goal_ty with
    | Rtype.Base (v, _, phi) ->
        let env = goal_env v in
        let acc = ref [ A.lconst 0 ] in
        let rec walk e =
          (match e with
          | App (q, [ Var w; i ]) when SS.mem q ctx.cquals && w = v -> (
              match A.ground env i with Some p -> acc := p :: !acc | None -> ())
          | _ -> ());
          match e with
          | App (_, l) | And l | Or l -> List.iter walk l
          | Add (a, b) | Sub (a, b) | Eq (a, b) | Gt (a, b) | Imp (a, b) | Iff (a, b) -> walk a; walk b
          | Not a | Forall (_, a) | Exists (_, a) -> walk a
          | _ -> ()
        in
        walk (simp (one_point (simp phi)));
        List.iter
          (fun (x, t) -> match t with Rtype.Base (_, Rtype.BInt, _) -> acc := A.latom x :: !acc | _ -> ())
          ctx.params;
        ctx.probes <- List.sort_uniq compare !acc
    | _ -> ());
    (* the elements of the list inputs at the probes *)
    List.iter
      (fun (x, t) ->
        match t with
        | Rtype.Base (_, b, _) when has_content ctx b ->
            let a = Hashtbl.find ctx.av x in
            Hashtbl.replace ctx.av x (with_probes ctx a (fun q p -> Some (opaque_elem ctx q x p)))
        | _ -> ())
      ctx.params;
    List.iter
      (fun q ->
        match the_trans q with
        | Some { sym = E_const c | E_var c; rigid = false; _ } -> (
            match (schema ctx q).Rtype.ty with
            | Rtype.Base (v, _, phi) ->
                Hashtbl.replace ctx.av c (A.extract (goal_env v) phi);
                ctx.leaves <- q :: ctx.leaves
            | _ -> ())
        | Some { rigid = true; _ } when base_bt ctx q <> None -> ctx.leaves <- q :: ctx.leaves
        | _ -> ())
      ctx.root.own;
    match ctx.goal_ty with
    | Rtype.Base (v, gb, phi) ->
        let base = A.extract (goal_env v) phi in
        (* the goal's elements at the probes: necessary conditions *)
        ctx.goal_av <-
          (if has_content ctx gb then
             with_probes ctx base (fun q p ->
                 A.clause_elem
                   (A.mk_env ~cquals:ctx.cquals ~self_val:(fun m -> A.SM.find_opt m base) ~vv:v
                      ~resolve:(resolve ctx []) ~inputs:ctx.inputs ())
                   ~decls:ctx.pre_decls ~pre:ctx.pre phi q p)
           else base);
        (* the inputs and constants were indexed before their abstract values were known *)
        Hashtbl.reset ctx.root.buckets;
        List.iter (fun q -> register ctx ctx.root q) (List.rev ctx.root.own);
        log ctx 1 "[goal-directed] probes %s; goal: %s%s"
          (String.concat ", " (List.map A.lin_str ctx.probes))
          (A.aval_str ctx.goal_av)
          (if ctx.gd then "" else " (inactive in this round)")
    | _ -> ())

(* ------------------------------------------------------------------------ *)
(* Lines (2), (10): NEmpty.  For the outermost scope the candidates are
   connected to q_goal by Q-goal transitions; for a branch scope the check is
   the corresponding conjunct of the e-if constraint. *)

(* with Prune disabled, the constraints of a run are checked here, lazily *)
(* With Prune disabled, the constraints of a run are checked here, lazily, in
   the environment of the scope that uses the term (a precondition may hold
   only under the branch condition).  Results are cached per scope; the
   transition's own status is set only by checks in its own scope.  Returns
   the failing obligation, if any. *)
let lazy_cache : (int * int, bool * Satisfy.obligation option) Hashtbl.t = Hashtbl.create 1024

let rec run_ok ctx s (q : state) : bool * Satisfy.obligation option =
  match the_trans q with
  | None -> (false, None)
  | Some d -> (
      let ok, ob =
        match d.status with
        | Holds -> (true, None)
        | Bottom when d.target.scope = s.id -> (false, None)
        | _ -> (
            match Hashtbl.find_opt lazy_cache (s.id, d.tid) with
            | Some r -> r
            | None ->
                let r = Satisfy.eval ~gamma:(gamma ctx s) d d.psi in
                Hashtbl.replace lazy_cache (s.id, d.tid) r;
                if d.target.scope = s.id then d.status <- (if fst r then Holds else Bottom);
                r)
      in
      if not ok then (false, ob)
      else
        let kids =
          match d.sym with
          | E_app -> [ d.children.(1); d.children.(2) ]
          | E_if -> [ d.children.(1); d.children.(2); d.children.(3) ]
          | _ -> []
        in
        List.fold_left
          (fun acc k -> if fst acc then run_ok ctx s k else acc)
          (true, None) kids)

(* the run of an accepted term: its constraints hold where it is used *)
let rec mark_run (q : state) =
  match the_trans q with
  | Some d ->
      if d.status = Unchecked || d.status = Bottom then d.status <- Holds;
      (match d.sym with
      | E_app -> List.iter mark_run [ d.children.(1); d.children.(2) ]
      | E_if -> List.iter mark_run [ d.children.(1); d.children.(2); d.children.(3) ]
      | _ -> ())
  | None -> ()

let rec check_candidate ctx s q : bool = Prof.time "goal_check" (fun () -> check_candidate_ ctx s q)

and check_candidate_ ctx s q : bool =
  if Hashtbl.mem s.checked q.sid then false
  else (
    Smt.tag := "goal";
    Hashtbl.replace s.checked q.sid ();
    check_deadline ctx;
    let rok, rob = if ctx.cfg.prune then (true, None) else run_ok ctx s q in
    if not rok then (
      (match rob with
      | Some ob when s.nest < ctx.max_if_now -> s.blocked <- (ob, depth_of q) :: s.blocked
      | _ -> ());
      false)
    else
      (* a failed goal check is also a demand for a conditional (e-if): a
         condition may decide the part of the goal the term misses *)
      let record ob =
        match ob with
        | Some ob when s.nest < ctx.max_if_now -> s.blocked <- (ob, depth_of q) :: s.blocked
        | _ -> ()
      in
      if s == ctx.root && ctx.gd
         && (match av_of ctx q with
            | Some a -> not (A.compatible ~decls:ctx.pre_decls ~pre:ctx.pre a ctx.goal_av)
            | None -> false)
      then (
        incr n_gd_goal;
        false)
      else if s == ctx.root then (
        match Construction.q_goal ctx.a ctx.q_goal_ty ctx.goal_ty ctx.q_final q with
        | Some g ->
            let ok, ob = Satisfy.eval ~gamma:(gamma ctx s) g g.psi in
            g.status <- (if ok then Holds else Bottom);
            if not ok then (
              kill_trans ctx.a g;
              (* a failed goal check is not a reduction: not counted in #R *)
              ctx.a.n_removed <- ctx.a.n_removed - 1;
              record ob);
            ok
        | None -> false)
      else
        let dummy =
          { sid = -1; kind = Final_state; scope = s.id; trans = []; users = []; alive = true }
        in
        match Construction.q_goal ~register:false ctx.a ctx.q_goal_ty ctx.goal_ty dummy q with
        | Some g ->
            let ok, ob = Satisfy.eval ~gamma:(gamma ctx s) g g.psi in
            if not ok then record ob;
            ok
        | None -> false)

let goal_candidates ctx s =
  visible s
  |> List.filter (fun q ->
         q.alive
         && (match the_trans q with Some { sym = E_var _ | E_const _ | E_app | E_if; _ } -> true | _ -> false)
         && base_bt ctx q = Some ctx.goal_bt)
  |> List.sort (fun q1 q2 -> compare (depth_of q1, q1.sid) (depth_of q2, q2.sid))

let try_if ctx s =
  List.iter
    (fun (qb, st, se) ->
      if s.solution = None then
        match (st.solution, se.solution) with
        | Some qt, Some qe -> (
            match Construction.e_if ctx.a ~scope:s.id qb qt qe ctx.goal_ty with
            | Some d ->
                d.level <- ctx.level;
                d.depth <- List.fold_left max 0 (List.map depth_of [ qb; qt; qe ]);
                let ok, _ = Satisfy.eval ~gamma:(gamma ctx s) d d.psi in
                if ok then (
                  d.status <- Holds;
                  s.own <- d.target :: s.own;
                  log ctx 1 "  [scope %d] if %s: both branches solved" s.id
                    (match the_trans qb with Some b -> b.bvar | None -> "?");
                  if s == ctx.root then ignore (check_candidate ctx s d.target)
                  else Hashtbl.replace s.checked d.target.sid ();
                  s.solution <- Some d.target)
                else (
                  d.status <- Bottom;
                  kill_trans ctx.a d)
            | None -> ())
        | _ -> ())
    (List.rev s.splits)

let nempty ctx : state option =
  let order = List.stable_sort (fun x y -> compare y.nest x.nest) ctx.scopes in
  List.iter
    (fun s ->
      if s.solution = None then (
        try_if ctx s;
        if s.solution = None then
          List.iter
            (fun q ->
              if s.solution = None && check_candidate ctx s q then (
                log ctx 1 "  [scope %d] goal satisfied by state %d" s.id q.sid;
                mark_run q;
                s.solution <- Some q))
            (goal_candidates ctx s)))
    order;
  ctx.root.solution

(* ------------------------------------------------------------------------ *)
(* Lines (8)-(9): Similarity and Minimize, applied to each new saturated
   transition as it is created (before any other transition uses it).

   s-trans compares the new delta_i with the visible transitions delta_j of the
   same base type over the same query arguments (or none), smallest first.  If
   SubType(delta_j |> type, delta_i |> type) holds, delta_i is similar to the
   more specific delta_j and m-trans removes delta_i (the supertype).  When the
   two types are equivalent, delta_i is kept as an alternative transition of
   delta_j's state: the state then denotes both terms. *)

let take n q =
  let r = ref [] and i = ref 0 in
  (try
     Queue.iter
       (fun x ->
         if !i >= n then raise Exit;
         r := x :: !r;
         incr i)
       q
   with Exit -> ());
  List.rev !r

let n_alts = ref 0

(* MEASUREMENT (temporary): HEGEL_SIMLOG=<dir> logs every similarity pair
   (batch, index, new term, candidate, answer) to <dir>/pairs.tsv and the
   text of each batch to <dir>/b<n>.smt2 *)
let sim_log_dir = lazy (Sys.getenv_opt "HEGEL_SIMLOG")
let sim_log_oc = lazy (Option.map (fun d -> open_out (Filename.concat d "pairs.tsv")) (Lazy.force sim_log_dir))
let sim_batch_no = ref 0

let sim_log ctx (di : transition) (djs : transition list) =
  match (Lazy.force sim_log_dir, Lazy.force sim_log_oc) with
  | Some d, Some oc ->
      let rec ts q =
        match the_trans q with
        | Some { sym = E_var x | E_const x; _ } -> x
        | Some ({ sym = E_app; _ } as t) -> "(" ^ ts t.children.(1) ^ " " ^ ts t.children.(2) ^ ")"
        | _ -> "?"
      in
      let text, answers = !Smt.last_batch in
      incr sim_batch_no;
      let f = open_out (Filename.concat d (Printf.sprintf "b%05d.smt2" !sim_batch_no)) in
      output_string f text;
      close_out f;
      List.iteri
        (fun i dj ->
          Printf.fprintf oc "%d\t%d\t%s\t%s\t%s\t%s\t%s\n" !sim_batch_no i (ts di.target) (ts dj.target)
            di.bvar dj.bvar
            (match List.nth_opt answers i with Some a -> a | None -> "?"))
        djs;
      flush oc;
      ignore ctx
  | _ -> ()

let similar_existing ctx s (di : transition) : transition option =
  match bucket_key ctx di.target di with
  | None -> None
  | Some key ->
      let ti = ty_of ctx di.target in
      (* the bucket of the new term, and the one of terms using no query argument *)
      let bt = match String.index_opt key '|' with Some i -> String.sub key 0 i | None -> key in
      let av =
        let n = String.length bucket_sep in
        let rec find i =
          if i + n > String.length key then ""
          else if String.sub key i n = bucket_sep then String.sub key (i + n) (String.length key - i - n)
          else find (i + 1)
        in
        find 0
      in
      let nodeps = bt ^ "|" ^ bucket_sep ^ av in
      let keys = if key = nodeps then [ key ] else [ key; nodeps ] in
      let rec chain sc acc =
        let acc =
          List.fold_left
            (fun acc k ->
              match Hashtbl.find_opt sc.buckets k with Some b -> b :: acc | None -> acc)
            acc keys
        in
        match sc.parent with Some p -> chain p acc | None -> acc
      in
      let cands =
        List.concat_map (fun b -> take ctx.cfg.sim_cap b) (chain s [])
        |> List.filter_map (fun q ->
               if q.alive then
                 match the_trans q with
                 | Some dj when dj != di && dj.depth <= di.depth -> Some dj
                 | _ -> None
               else None)
        |> List.sort (fun x y -> compare (x.depth, x.tid) (y.depth, y.tid))
      in
      let rec firstn n = function [] -> [] | x :: r -> if n = 0 then [] else x :: firstn (n - 1) r in
      (* goal-directed search: SubType(dj, di) needs dj's measures to agree
         with di's; a candidate whose measures differ (for some input) is not
         compared (skipping a comparison only keeps both terms) *)
      let cands =
        if not ctx.cfg.goal_directed then cands
        else
          match av_of ctx di.target with
          | None -> cands
          | Some ai ->
              List.filter
                (fun dj ->
                  match av_of ctx dj.target with
                  | None -> true
                  | Some aj ->
                      A.SM.for_all
                        (fun m vi ->
                          match A.SM.find_opt m aj with
                          | Some vj ->
                              A.decide ~decls:ctx.pre_decls ~pre:ctx.pre vj vi <> A.Refuted
                          | None -> true)
                        ai
                      || (incr n_gd_sim; false))
                cands
      in
      let cands = firstn ctx.cfg.sim_cap cands in
      (* goal-directed search: compare only terms whose abstract value is
         informative (an int's value, or at least two elements of a list):
         on nth1 such comparisons merge 44-91% of the time, the others 6-19%
         (skipping a comparison only keeps both terms) *)
      let cands =
        if (not ctx.cfg.goal_directed) || cands = [] then cands
        else
          match (av_of ctx di.target, base_bt ctx di.target) with
          | Some a, Some bt ->
              let has_value = A.SM.mem A.value_m a in
              let n_elems = A.SM.fold (fun m _ n -> if String.contains m '@' then n + 1 else n) a 0 in
              let informative =
                if bt = Rtype.BInt then has_value
                else if has_content ctx bt then n_elems >= 2
                else true
              in
              if informative then cands
              else (
                n_gd_sim := !n_gd_sim + List.length cands;
                [])
          | _ -> cands
      in
      check_deadline ctx;
      (* s-trans for base types, SubType(delta_j |> type, delta_i |> type) =
         same base type /\ [[Gamma]] /\ phi_j[v/v_j] => phi_i[v/v_i]: the
         environment of delta_i is sent once, each candidate adds its own *)
      match ti with
      | Rtype.Base (vi, bti, phii) -> (
          let v = fresh "sim" in
          let di_decls, di_facts = gamma ~self:true ctx s di in
          let items, decls =
            List.fold_left
              (fun (items, decls) dj ->
                match ty_of ctx dj.target with
                | Rtype.Base (vj, btj, phij) when btj = bti ->
                    let dd, df = gamma ~self:true ctx s dj in
                    let df = List.filter (fun f -> not (List.mem f di_facts)) df in
                    ((dj, (df @ [ rename vj v phij ], rename vi v phii)) :: items, dd @ decls)
                | _ -> (items, decls))
              ([], []) cands
          in
          let items = List.rev items in
          incr Reduction.n_sim_checks;
          Smt.tag := "sim";
          Smt.query_timeout := Some !Reduction.sim_timeout_ms;
          let r =
            try
              Smt.first_valid
                ~decls:(((v, Rtype.sort_of bti) :: di_decls) @ decls)
                di_facts (List.map snd items)
            with Smt.Undeclared x ->
              Printf.eprintf "[hegel] warning: no sort for %s in a similarity check\n%!" x;
              None
          in
          Smt.query_timeout := None;
          sim_log ctx di (List.map fst items);
          match r with Some i -> Some (fst (List.nth items i)) | None -> None)
      | Rtype.Arrow _ -> None

(* NEmpty, checked for each new term of the query's base type (the order in
   which Algorithm 1 inspects the terms of a level is not fixed); a solved
   branch scope makes the enclosing scope try its conditionals at once. *)
let rec bubble ctx s =
  match s.parent with
  | Some p when p.solution = None ->
      try_if ctx p;
      (match p.solution with
      | Some q -> if p == ctx.root then raise (Found q) else bubble ctx p
      | None -> ())
  | _ -> ()

(* MEASUREMENT (temporary): HEGEL_SUMMARIES=<file> writes, for every new
   base-typed term, its summary: environment of its arguments, and its type
   with the value variable renamed to v. *)
let summ_oc =
  lazy
    (match Sys.getenv_opt "HEGEL_SUMMARIES" with
    | Some f ->
        let oc = open_out f in
        at_exit (fun () ->
            close_out oc;
            let pc = open_out (f ^ ".preamble") in
            List.iter (fun c -> output_string pc (c ^ "\n")) (List.rev !Smt.preamble);
            close_out pc);
        Some oc
    | None -> None)

let rec term_str q =
  match the_trans q with
  | Some { sym = E_var x | E_const x; _ } -> x
  | Some ({ sym = E_app; _ } as d) -> "(" ^ term_str d.children.(1) ^ " " ^ term_str d.children.(2) ^ ")"
  | _ -> "?"

let dump_summary ctx s (di : transition) =
  match Lazy.force summ_oc with
  | None -> ()
  | Some oc -> (
      match ty_of ctx di.target with
      | Rtype.Base (vi, bt, phi) -> (
          try
            let decls, facts = gamma ctx s di in
            let phi = rename vi "v" phi in
            let decls = ("v", Rtype.sort_of bt) :: decls in
            let free = List.fold_left (fun a f -> SS.union a (fv f)) (fv phi) facts in
            let decls = List.sort_uniq compare (List.filter (fun (x, _) -> SS.mem x free) decls) in
            Printf.fprintf oc "%d\t%d\t%d\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" di.target.sid di.depth s.id
              (Rtype.bt_str bt)
              (Option.value ~default:"" (bucket_key ctx di.target di))
              (String.concat ";" (List.map (fun (x, so) -> smt_var x ^ ":" ^ smt_sort so) decls))
              (String.concat " ;; " (List.map (to_smt SS.empty) facts))
              (to_smt SS.empty phi) (term_str di.target)
              (match Hashtbl.find_opt ctx.av di.bvar with Some a -> Abstraction.aval_str a | None -> "-")
          with _ -> ())
      | _ -> ())

let after_new ctx s (di : transition) =
  let q = di.target in
  s.fresh <- di :: s.fresh;
  set_av ctx di;
  dump_summary ctx s di;
  if s.solution = None && base_bt ctx q = Some ctx.goal_bt && check_candidate ctx s q then (
    log ctx 1 "  [scope %d] goal satisfied by state %d" s.id q.sid;
    mark_run q;
    s.solution <- Some q;
    if s == ctx.root then raise (Found q) else bubble ctx s)

(* Lines (8)-(9) for the new transitions of a scope, in creation order, once
   the iteration has found no solution (NEmpty(A) = NEmpty(A_min): m-trans only
   removes a transition in favour of a more specific one, which satisfies the
   goal whenever the removed one does). *)
let rec reduce_scope ctx s = Prof.time "reduce_scope" (fun () -> reduce_scope_ ctx s)

and reduce_scope_ ctx s =
  List.iter
    (fun di ->
      if di.t_alive && not (useful ctx di.target) then incr n_irrelevant
      else if di.t_alive then
        let merged =
          if ctx.cfg.similarity && di.depth < ctx.cfg.k then
            match similar_existing ctx s di with
            | Some dj ->
                log ctx 2 "    similar: %s <~ %s" dj.bvar di.bvar;
                let q = di.target in
                let ti = ty_of ctx q and tj = ty_of ctx dj.target in
                (* equivalent types: di becomes an alternative of dj's state *)
                if Reduction.similar ctx.a ~gamma:(gamma_d ctx) ~scope:s.id (q, ti) (dj.target, tj)
                then (
                  incr n_alts;
                  Hashtbl.replace ctx.alts dj.target.sid
                    (di :: Option.value ~default:[] (Hashtbl.find_opt ctx.alts dj.target.sid)));
                ignore (Reduction.minimize ctx.a [ (dj, di) ]);
                true
            | None -> false
          else false
        in
        if not merged then register ctx s di.target)
    (List.rev s.fresh);
  s.fresh <- []

(* ------------------------------------------------------------------------ *)
(* Line (6): Transition.  e-app for every head (library function or
   functional query argument) and every tuple of visible argument states of
   the right shapes, producing the terms of size exactly n (n - 1 calls in the
   arguments, each shared call counted once).  Prune (7) is applied to each
   new transition in [app], NEmpty in [after_new]; Similarity and Minimize
   (8, 9) run on the new transitions once the iteration has no solution
   ([reduce_scope]). *)

let rec expand_scope ctx s n = Prof.time "expand_scope" (fun () -> expand_scope_ ctx s n)

and expand_scope_ ctx s n =
  let vis = visible s in
  ctx.heads <- List.filter (is_head ctx) vis;
  let idx = Hashtbl.create 64 in
  List.iter
    (fun q ->
      match shape_key ctx q with
      | Some k ->
          let ed = eff_depth ctx q in
          if ed <= n - 1 && useful ctx q then
            Hashtbl.replace idx k ((q, ed) :: Option.value ~default:[] (Hashtbl.find_opt idx k))
      | None -> ())
    vis;
  Hashtbl.filter_map_inplace
    (fun _ l -> Some (List.sort (fun (q1, d1) (q2, d2) -> compare (d1, q1.sid) (d2, q2.sid)) l))
    idx;
  let rec extend h args qcur ty acc =
    check_deadline ctx;
    match ty with
    | Rtype.Base _ -> ()
    | Rtype.Arrow (_, tin, tout) ->
        let last = Rtype.is_base tout in
        let cands =
          Option.value ~default:[] (Hashtbl.find_opt idx (Rtype.shape_str (Rtype.shape tin)))
        in
        List.iter
          (fun (qa, _) ->
            let acc' = IS.union acc (as_arg ctx qa) in
            let c = IS.cardinal acc' in
            if c <= n - 1 && ((not last) || c = n - 1) && qcur.alive && qa.alive
               && ((not last) || gd_keep ctx n h (List.rev (qa :: args)) acc')
            then
              match app ctx s qcur qa with
              | None -> ()
              | Some (q, fresh) ->
                  if not last then (if q.alive then extend h (qa :: args) q (ty_of ctx q) acc')
                  else if fresh && q.alive then
                    match the_trans q with Some t -> after_new ctx s t | None -> ())
          cands
  in
  List.iter
    (fun h ->
      let sch = schema ctx h in
      if relevant ctx (Rtype.result_btype sch.Rtype.ty) n then extend h [] h sch.Rtype.ty IS.empty)
    ctx.heads

(* ------------------------------------------------------------------------ *)
(* e-if: conditions demanded by blocked obligations (see the header). *)

let bool_condition ctx q =
  match the_trans q with
  | Some ({ sym = E_var _ | E_const _ | E_app; _ } as d) -> (
      match (Construction.schema_of_expr ctx.a d).Rtype.ty with
      | Rtype.Base (_, Rtype.BBool, phi) -> Some (d, phi)
      | _ -> None)
  | _ -> None

let rec expand_and_reduce ctx s l =
  expand_scope ctx s l;
  reduce_scope ctx s

and make_split ctx s qb =
  Hashtbl.replace s.tried qb.sid ();
  let st = new_scope ctx (Some s) (Some (qb, true)) in
  let se = new_scope ctx (Some s) (Some (qb, false)) in
  s.splits <- (qb, st, se) :: s.splits;
  log ctx 1 "  [scope %d] split on %s -> scopes %d / %d" s.id
    (match the_trans qb with Some b -> b.bvar | None -> "?")
    st.id se.id;
  (* catch up: the levels already enumerated, under the branch condition *)
  List.iter
    (fun c ->
      for l = 1 to ctx.level do
        expand_and_reduce ctx c l
      done)
    [ st; se ]

let demand ctx s =
  if s.nest < ctx.max_if_now && s.solution = None && (s.blocked <> [] || s.demands <> []) then (
    Smt.tag := "demand";
    let blocked = s.blocked in
    s.blocked <- [];
    List.iter
      (fun ((ob : Satisfy.obligation), dep) ->
        if dep <= ctx.cfg.k && List.length s.demands < 60 then
          match ob.Satisfy.o_goal with
          | Imp (f1, f2) ->
              List.iter
                (fun c ->
                  let key = to_string c in
                  if (not (Hashtbl.mem s.demand_keys key)) && List.length s.demands < 60 then (
                    Hashtbl.add s.demand_keys key ();
                    check_deadline ctx;
                    if
                      Smt.valid ~decls:ob.Satisfy.o_decls (ob.Satisfy.o_hyps @ [ f1 ]) c
                      <> Smt.Valid
                    then s.demands <- s.demands @ [ (ob, f1, c) ]))
                (conjuncts f2)
          | _ -> ())
      blocked;
    let items = s.demands in
    if items <> [] then (
      let cands =
        visible s
        |> List.filter_map (fun q ->
               if Hashtbl.mem s.tried q.sid || eff_depth ctx q >= ctx.cfg.k then None
               else Option.map (fun x -> (q, x)) (bool_condition ctx q))
      in
      let scored =
        List.filter_map
          (fun (q, (db, phi)) ->
            (* prefilter: the condition and the conjunct share a qualifier or a
               program variable *)
            let key e = SS.union (quals e) (fv e) in
            let vv =
              match (Construction.schema_of_expr ctx.a db).Rtype.ty with
              | Rtype.Base (v, _, _) -> v
              | Rtype.Arrow _ -> ""
            in
            let qb_keys = SS.remove vv (key phi) in
            let relevant_items =
              List.filter (fun (_, _, c) -> not (SS.is_empty (SS.inter (key c) qb_keys))) items
            in
            if relevant_items = [] then None
            else
              let gd, gf = gamma ~self:true ctx s db in
              let n =
                List.fold_left
                  (fun n ((ob : Satisfy.obligation), f1, c) ->
                    check_deadline ctx;
                    let decls = ob.Satisfy.o_decls @ gd in
                    let hyps = ob.Satisfy.o_hyps @ gf @ [ f1 ] in
                    let dec pol =
                      Smt.valid ~decls (Eq (Var db.bvar, BoolLit pol) :: hyps) c = Smt.Valid
                    in
                    if dec true || dec false then n + 1 else n)
                  0 relevant_items
              in
              if n > 0 then Some (n, q, db) else None)
          cands
        |> List.sort (fun (n1, q1, _) (n2, q2, _) ->
               compare (-n1, depth_of q1, q1.sid) (-n2, depth_of q2, q2.sid))
      in
      let made = ref 0 in
      List.iter
        (fun (_, q, db) ->
          if !made < ctx.cfg.splits then (
            let decls, facts = gamma ~self:true ctx s db in
            let sat pol =
              Smt.satisfiable ~decls (Eq (Var db.bvar, BoolLit pol) :: facts) <> Smt.Unsat
            in
            if sat true && sat false then (
              incr made;
              make_split ctx s q)
            else Hashtbl.replace s.tried q.sid ()))
        scored))

(* ------------------------------------------------------------------------ *)
(* Lines (5)-(13): Enumerate *)

let rec enumerate ctx : state option =
  if ctx.level < ctx.cfg.k then (
    (* e-if: conditions demanded by the previous level *)
    List.iter (fun s -> if s.solution = None then demand ctx s) ctx.scopes;
    ctx.level <- ctx.level + 1;
    let d = ctx.level in
    let before = !Reduction.n_merged in
    let active = List.filter (fun s -> s.solution = None) ctx.scopes in
    (* (6) Transition, with (7) Prune applied to every new transition *)
    List.iter (fun s -> expand_scope ctx s d) active;
    let nfresh = List.fold_left (fun n s -> n + List.length s.fresh) 0 active in
    (* (10) NEmpty before (8)-(9), see reduce_scope *)
    match nempty ctx with
    | Some q -> Some q
    | None ->
    (* (8) Similarity, (9) Minimize *)
    List.iter (fun s -> reduce_scope ctx s) ctx.scopes;
    let ty, ex, tr = count_live ctx.a in
    log ctx 1
      "[size %d] new terms %d, merged %d, pruned %d, irrelevant %d | live states %d (expr %d) transitions %d \
       | scopes %d | SMT %d (%.1fs) | goal-directed: skipped goal checks %d, not built %d (size k) %d (size k-1)"
      d nfresh (!Reduction.n_merged - before) !Reduction.n_pruned !n_irrelevant (ty + ex) ex tr
      (List.length ctx.scopes) !Smt.n_queries !Smt.time_spent !n_gd_goal !n_gd_prune0 !n_gd_prune1;
    (* (12) *)
    enumerate ctx)
  else None

(* ------------------------------------------------------------------------ *)
(* Extraction of the program from [[A]]: A-normal form with let-bindings for
   the binding variables, conditionals in tail position. *)

type ir =
  | I_let of string * string * string list * ir
  | I_if of string * ir * ir
  | I_ret of string
  | I_app of string * string list

let build_ir (t : term) : ir =
  let is_bound emitted acc b = SS.mem b emitted || List.exists (fun (x, _, _) -> x = b) acc in
  let rec binds emitted acc t =
    match t with
    | T_var x | T_const x -> (acc, x)
    | T_if _ -> failwith "conditional in argument position"
    | T_app (d, _, _) ->
        if is_bound emitted acc d.bvar then (acc, d.bvar)
        else
          let head, args = spine emitted acc t in
          let acc, atoms =
            List.fold_left
              (fun (acc, atoms) a ->
                let acc, at = binds emitted acc a in
                (acc, atoms @ [ at ]))
              (acc, []) args
          in
          (acc @ [ (d.bvar, head, atoms) ], d.bvar)
  and spine emitted acc t =
    match t with
    | T_app (_, f, a) -> (
        match f with
        | T_var x | T_const x -> (x, [ a ])
        | T_app (df, _, _) when not (is_bound emitted acc df.bvar) ->
            let h, args = spine emitted acc f in
            (h, args @ [ a ])
        | T_app (df, _, _) -> (df.bvar, [ a ])
        | T_if _ -> failwith "conditional in function position")
    | _ -> failwith "spine"
  in
  let wrap acc body = List.fold_right (fun (b, h, args) k -> I_let (b, h, args, k)) acc body in
  let rec go emitted t =
    match t with
    | T_if (_, b, tt_, te) ->
        let acc, ab = binds emitted [] b in
        let emitted' = List.fold_left (fun e (x, _, _) -> SS.add x e) emitted acc in
        wrap acc (I_if (ab, go emitted' tt_, go emitted' te))
    | _ -> (
        let acc, at = binds emitted [] t in
        match List.rev acc with
        | (b, h, args) :: rest when b = at -> wrap (List.rev rest) (I_app (h, args))
        | _ -> wrap acc (I_ret at))
  in
  go SS.empty t

let rename_ir (taken : SS.t) (ir : ir) : ir =
  let tbl = Hashtbl.create 16 and n = ref 0 in
  let name x =
    if String.length x > 1 && x.[0] = '_' then (
      match Hashtbl.find_opt tbl x with
      | Some y -> y
      | None ->
          let rec pick () =
            incr n;
            let y = "t" ^ string_of_int !n in
            if SS.mem y taken then pick () else y
          in
          let y = pick () in
          Hashtbl.add tbl x y;
          y)
    else x
  in
  let rec go = function
    | I_let (b, h, args, k) ->
        let b = name b in
        let h = name h in
        let args = List.map name args in
        I_let (b, h, args, go k)
    | I_if (c, t, e) ->
        let c = name c in
        I_if (c, go t, go e)
    | I_ret x -> I_ret (name x)
    | I_app (h, args) -> I_app (name h, List.map name args)
  in
  go ir

let rec ir_calls = function
  | I_let (_, _, _, k) -> 1 + ir_calls k
  | I_if (_, t, e) -> ir_calls t + ir_calls e
  | I_ret _ -> 0
  | I_app _ -> 1

let rec ir_branches = function
  | I_let (_, _, _, k) -> ir_branches k
  | I_if (_, t, e) -> 1 + ir_branches t + ir_branches e
  | I_ret _ | I_app _ -> 0

let rec ocaml_of ind = function
  | I_let (b, h, args, k) ->
      Printf.sprintf "%slet %s = %s %s in\n%s" ind b h (String.concat " " args) (ocaml_of ind k)
  | I_if (c, t, e) ->
      Printf.sprintf "%sif %s then\n%s\n%selse\n%s" ind c
        (ocaml_of (ind ^ "  ") t)
        ind
        (ocaml_of (ind ^ "  ") e)
  | I_ret x -> ind ^ x
  | I_app (h, args) -> Printf.sprintf "%s%s %s" ind h (String.concat " " args)

let rec sexpr_of = function
  | I_let (b, h, args, k) ->
      Printf.sprintf "(let %s (%s %s) %s)" b h (String.concat " " args) (sexpr_of k)
  | I_if (c, t, e) -> Printf.sprintf "(if %s %s %s)" c (sexpr_of t) (sexpr_of e)
  | I_ret x -> x
  | I_app (h, args) -> Printf.sprintf "(%s %s)" h (String.concat " " args)

(* ------------------------------------------------------------------------ *)
(* LTASynthesize *)

type stats = {
  st_time : float;
  st_levels : int;
  st_states_created : int;  (* |Q| : states built, before reductions *)
  st_states_live : int;  (* |Q|min : states left after the reductions *)
  st_expr_live : int;
  st_trans_created : int;
  st_trans_live : int;
  st_removed : int;  (* #R : transitions removed by Prune and Minimize *)
  st_pruned : int;
  st_merged : int;
  st_scopes : int;
  st_max_if : int;
  st_ill_formed : int;  (* constraints violating Definition 7 *)
  st_cyclic : int;
}

type result = {
  program : (string * string * int * int) option;  (* OCaml, s-expression, #C, #B *)
  stats : stats;
  timed_out : bool;
}

let split_goal (t : Rtype.t) =
  let rec go = function
    | Rtype.Arrow (x, a, r) ->
        let ps, res = go r in
        ((x, a) :: ps, res)
    | Rtype.Base _ as b -> ([], b)
  in
  go t

let lta_synthesize cfg spec (params, goal_ty) max_if_now deadline =
  let a = Lta.create () in
  let goal_bt = match goal_ty with Rtype.Base (_, b, _) -> b | _ -> assert false in
  let q_goal_ty = Construction.wf_type a goal_ty in
  let q_final = new_state a Final_state 0 in
  a.finals <- [ q_final ];
  let rec ctx =
    {
      cfg;
      max_if_now;
      spec;
      a;
      params;
      goal_ty;
      goal_bt;
      q_goal_ty;
      q_final;
      root;
      scopes = [];
      scope_tbl = Hashtbl.create 16;
      rigid = [];
      dist = Hashtbl.create 16;
      darg = Hashtbl.create 16;
      prod = Hashtbl.create 16;
      deadline;
      level = 0;
      rdeps = Hashtbl.create 1024;
      cs = Hashtbl.create 4096;
      alts = Hashtbl.create 64;
      gd = cfg.goal_directed && max_if_now = 0;
      av = Hashtbl.create 4096;
      goal_av = Abstraction.top;
      pre = [];
      pre_decls = [];
      inputs = SS.empty;
      tmemo = Hashtbl.create 1024;
      smemo = Hashtbl.create 1024;
      leaves = [];
      heads = [];
      cquals = SS.empty;
      probes = [];
      elem_memo = Hashtbl.create 4096;
    }
  and root =
    {
      id = 0;
      parent = None;
      cond = None;
      nest = 0;
      own = [];
      memo = Hashtbl.create 1024;
      blocked = [];
      demands = [];
      demand_keys = Hashtbl.create 16;
      splits = [];
      tried = Hashtbl.create 8;
      checked = Hashtbl.create 64;
      solution = None;
      fresh = [];
      buckets = Hashtbl.create 64;
    }
  in
  Hashtbl.replace ctx.scope_tbl 0 root;
  Hashtbl.reset lazy_cache;
  ctx.scopes <- [ root ];
  (* (1) A0 <- WF(F, A_bot) *)
  wf ctx;
  gd_setup ctx;
  let tys =
    List.map (fun (c : SpecFront.component) -> c.SpecFront.schema.Rtype.ty) spec.SpecFront.components
    @ List.map snd params
  in
  compute_dist ctx
    (List.filter_map (function Rtype.Base (_, b, _) -> Some b | Rtype.Arrow _ -> None) tys)
    tys;
  if cfg.verbose > 1 then
    Hashtbl.iter
      (fun b d ->
        log ctx 2 "  dist(%s) = %d, dist_arg = %d, prod = %d" (Rtype.bt_str b) d (cost ctx.darg b)
          (cost ctx.prod b))
      ctx.dist;
  log ctx 1 "[A0] %d states, %d transitions" a.n_created_states a.n_created_trans;
  (* (2)-(4) *)
  let sol =
    try
      match nempty ctx with
      | Some q -> `Found q
      | None -> ( match enumerate ctx with Some q -> `Found q | None -> `Bottom)
    with
    | Found q -> `Found q
    | Timeout -> `Timeout
  in
  (ctx, sol)

let make_stats ctx t0 =
  let a = ctx.a in
  let ty, ex, tr = count_live a in
  let bad, ncyc = ill_formed_constraints a in
  {
    st_time = Unix.gettimeofday () -. t0;
    st_levels = ctx.level;
    st_states_created = a.n_created_states;
    st_states_live = ty + ex;
    st_expr_live = ex;
    st_trans_created = a.n_created_trans;
    st_trans_live = tr;
    st_removed = a.n_removed;
    st_pruned = !Reduction.n_pruned;
    st_merged = !Reduction.n_merged;
    st_scopes = List.length ctx.scopes;
    st_max_if = ctx.max_if_now;
    st_ill_formed = List.length bad;
    st_cyclic = ncyc;
  }

let extract ctx (q : state) =
  let sat d =
    match d.status with
    | Holds -> true
    | Bottom -> false
    | Unchecked ->
        let ok, _ = Satisfy.eval ~gamma:(gamma_d ctx) d d.psi in
        d.status <- (if ok then Holds else Bottom);
        ok
  in
  (* [[A]] restricted to the goal transition of q *)
  let goal_trans =
    List.filter (fun g -> g.status = Holds && g.children.(1) == q) (live_trans ctx.q_final)
  in
  let terms =
    match goal_trans with
    | g :: _ -> denote_trans ~sat ~limit:1 g
    | [] -> denote ~sat ~limit:1 q
  in
  match terms with
  | [] -> None
  | t :: _ ->
      let taken =
        SS.of_list
          (List.map fst ctx.params
          @ List.map (fun (c : SpecFront.component) -> c.SpecFront.cname) ctx.spec.SpecFront.components)
      in
      let ir = rename_ir taken (build_ir t) in
      let header = "fun " ^ String.concat " " (List.map fst ctx.params) ^ " ->\n" in
      Some (header ^ ocaml_of "  " ir, sexpr_of ir, ir_calls ir, ir_branches ir)

let synthesize (cfg : config) (spec : SpecFront.spec) (goal : Rtype.t) : result =
  let t0 = Unix.gettimeofday () in
  let deadline = t0 +. cfg.timeout in
  let params, res = split_goal goal in
  (match res with
  | Rtype.Base _ -> ()
  | Rtype.Arrow _ -> failwith "the query must return a base type");
  List.iter (fun (q, args, r) -> Smt.declare_fun q args r) spec.SpecFront.quals;
  let rounds =
    if cfg.iterative_if then List.init (cfg.max_if + 1) (fun i -> i) else [ cfg.max_if ]
  in
  let rec go = function
    | [] -> assert false
    | m :: rest -> (
        if cfg.verbose > 0 then
          Printf.eprintf "== LTASynthesize with at most %d nested conditional(s), k = %d\n%!" m
            cfg.k;
        let ctx, sol = lta_synthesize cfg spec (params, res) m deadline in
        match sol with
        | `Found q -> { program = extract ctx q; stats = make_stats ctx t0; timed_out = false }
        | `Timeout -> { program = None; stats = make_stats ctx t0; timed_out = true }
        | `Bottom ->
            if rest = [] then { program = None; stats = make_stats ctx t0; timed_out = false }
            else go rest)
  in
  go rounds
