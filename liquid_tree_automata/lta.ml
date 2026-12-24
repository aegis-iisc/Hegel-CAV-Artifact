(* Liquid Tree Automata (Definition 2):  A = (Q, F, Q_f, Delta) with
   constrained transitions  f(q1, ..., qn) --psi--> q.

   - positions (Definition 1) are sequences of child indices; following the
     paper we use human-readable labels for them ("type", "fun", "arg", "in",
     "out", "ref", ...).  q |> p and delta |> p are as in Definition 5.
   - constraints psi are those of Fig. 5: true | false | p = p | p |= p |
     not | /\ | \/ | theta.psi, where theta = [p/p'] substitutes the symbol at
     position p for the symbol at position p' (Eq. 3).  Two forms that the
     paper's rules use in their notation are explicit here:
       C_kinst (M_kappa, psi)   the (M_kappa, M_alpha).delta of rule E-infer:
                                abstract refinements instantiated in psi;
       C_assume (p, b, psi)     the "(q_b |> ref) /\ SubType(...)" of rule
                                E-if: psi is checked assuming the condition
                                at position p holds (b = true) or not.
   - the alphabet F contains the symbols of lambda_lta: primitive types,
     predicates, variables, the type constructors tau(x, t, phi) and
     tau_->(in, out), abstractions over refinement variables, the refinement
     and type variables kappa/alpha, and the expression symbols x, c, app, if,
     plus the distinguished goal symbol of rule Q-goal.

   Each expression transition has the extra incoming "type" state at position 0
   (tech report Sec. 10.5) and a binding variable v_delta (rule R_Delta-GEN). *)

type label =
  | L_type
  | L_fun
  | L_arg
  | L_cond
  | L_then
  | L_else
  | L_var
  | L_base
  | L_ref
  | L_in
  | L_out
  | L_kappa
  | L_body
  | L_term
  | L_lhs
  | L_rhs

type position = label list

let label_str = function
  | L_type -> "type"
  | L_fun -> "fun"
  | L_arg -> "arg"
  | L_cond -> "cond"
  | L_then -> "then"
  | L_else -> "else"
  | L_var -> "var"
  | L_base -> "base"
  | L_ref -> "ref"
  | L_in -> "in"
  | L_out -> "out"
  | L_kappa -> "kappa"
  | L_body -> "body"
  | L_term -> "term"
  | L_lhs -> "lhs"
  | L_rhs -> "rhs"

let pos_str = function [] -> "eps" | p -> String.concat "." (List.map label_str p)

type symbol =
  | Prim of Rtype.btype  (* wf-prim *)
  | Pred of Logic.expr  (* wf-pred *)
  | Bvar of string  (* wf-var *)
  | Ty_base  (* wf-base:  tau(q_x, q_t, q_phi) *)
  | Ty_arrow of string  (* wf-arrow: tau_->(q_in, q_out), with its parameter *)
  | Ty_abs of string  (* WF-ABS-Q: forall kappa. tau  (q_kappa, q_tau) *)
  | Kappa of string  (* e-kappa *)
  | Alpha of string  (* e-alpha *)
  | E_var of string  (* e-var:   x(q_tau) *)
  | E_const of string  (* e-const: c(q_tau) *)
  | E_app  (* e-app:   app(q_tau, q_f, q_a) *)
  | E_if  (* e-if:    if(q_tau, q_b, q_t, q_f) *)
  | Goal  (* Q-goal:  goal(q_tau, q_term) *)
  | Sim  (* the pair (delta_i |> type, delta_j |> type) compared by S-trans *)

type theta = (position * position) list  (* [p/p'] : symbol at p replaces symbol at p' *)
type kinst = (string * (string list * Logic.expr)) list

type constr =
  | C_true
  | C_false
  | Syn_eq of position * position
  | Sem_ent of position * position
  | C_not of constr
  | C_and of constr list
  | C_or of constr list
  | C_subst of theta * constr
  | C_kinst of kinst * constr
  | C_assume of position * bool * constr

type kind = Type_state | Expr_state | Final_state

(* the result of checking  t |= psi  for a transition (Fig. 6) *)
type status = Unchecked | Holds | Bottom

type state = {
  sid : int;
  kind : kind;
  scope : int;
  mutable trans : transition list;  (* the transitions targeting this state *)
  mutable users : transition list;  (* the transitions having it as a child *)
  mutable alive : bool;
}

and transition = {
  tid : int;
  sym : symbol;
  children : state array;
  mutable psi : constr;
  target : state;
  mutable t_alive : bool;
  mutable bvar : string;  (* v_delta (R_Delta-GEN), or the variable's own name *)
  mutable depth : int;  (* number of nested library calls *)
  mutable rigid : bool;  (* a query argument (its identity matters) *)
  mutable status : status;
  mutable level : int;  (* the Enumerate iteration that created it *)
}

type automaton = {
  mutable next_state : int;
  mutable next_trans : int;
  states : (int, state) Hashtbl.t;
  type_cache : (string, state) Hashtbl.t;  (* hash-consed type sub-automata *)
  type_of : (int, Rtype.schema) Hashtbl.t;  (* type state -> the type it denotes *)
  mutable finals : state list;  (* Q_f *)
  mutable n_created_states : int;
  mutable n_created_trans : int;
  mutable n_removed : int;  (* transitions removed by Prune/Minimize (#R) *)
}

let create () =
  {
    next_state = 0;
    next_trans = 0;
    states = Hashtbl.create 1024;
    type_cache = Hashtbl.create 1024;
    type_of = Hashtbl.create 1024;
    finals = [];
    n_created_states = 0;
    n_created_trans = 0;
    n_removed = 0;
  }

let new_state a kind scope =
  let q = { sid = a.next_state; kind; scope; trans = []; users = []; alive = true } in
  a.next_state <- a.next_state + 1;
  a.n_created_states <- a.n_created_states + 1;
  Hashtbl.replace a.states q.sid q;
  q

let live_trans q = List.filter (fun d -> d.t_alive) q.trans

(* Add  sym(children) --psi--> target  to Delta. *)
let add_trans ?(register = true) a sym children psi target =
  let d =
    {
      tid = a.next_trans;
      sym;
      children;
      psi;
      target;
      t_alive = true;
      bvar = "";
      depth = 0;
      rigid = false;
      status = Unchecked;
      level = 0;
    }
  in
  a.next_trans <- a.next_trans + 1;
  if register then (
    a.n_created_trans <- a.n_created_trans + 1;
    target.trans <- d :: target.trans;
    Array.iter (fun q -> q.users <- d :: q.users) children);
  d

(* Normalization: a bottom transition is removed; a state without transitions
   denotes the empty set and is removed, and so is every transition using it. *)
let rec kill_trans a d =
  if d.t_alive then (
    d.t_alive <- false;
    a.n_removed <- a.n_removed + 1;
    if d.target.alive && live_trans d.target = [] && d.target.kind <> Final_state then
      kill_state a d.target)

and kill_state a q =
  if q.alive then (
    q.alive <- false;
    List.iter (fun u -> kill_trans a u) q.users)

(* the unique live transition of a state, when there is one *)
let the_trans q = match live_trans q with d :: _ -> Some d | [] -> None

exception Position_error of string

let child_index sym l =
  match (sym, l) with
  | (E_var _ | E_const _), L_type -> Some 0
  | E_app, L_type -> Some 0
  | E_app, L_fun -> Some 1
  | E_app, L_arg -> Some 2
  | E_if, L_type -> Some 0
  | E_if, L_cond -> Some 1
  | E_if, L_then -> Some 2
  | E_if, L_else -> Some 3
  | Goal, L_type -> Some 0
  | Goal, L_term -> Some 1
  | Sim, L_lhs -> Some 0
  | Sim, L_rhs -> Some 1
  | Ty_base, L_var -> Some 0
  | Ty_base, L_base -> Some 1
  | Ty_base, L_ref -> Some 2
  | Ty_arrow _, L_in -> Some 0
  | Ty_arrow _, L_out -> Some 1
  | Ty_abs _, L_kappa -> Some 0
  | Ty_abs _, L_body -> Some 1
  | _ -> None

(* Definition 5:  q |> eps = {q};  q |> j.p = U_i (delta_i |> j.p);
   delta |> j.p = q_j |> p.  An abstraction forall kappa.tau is transparent
   for the type labels (its body is the type). *)
let rec states_at (d : transition) (p : position) : state list =
  match p with
  | [] -> [ d.target ]
  | l :: rest -> (
      match (d.sym, l) with
      | Ty_abs _, (L_in | L_out | L_var | L_base | L_ref) -> states_from d.children.(1) p
      | _ -> (
          match child_index d.sym l with
          | Some i -> states_from d.children.(i) rest
          | None -> []))

and states_from q p =
  match p with [] -> [ q ] | _ -> List.concat_map (fun d -> states_at d p) (live_trans q)

let trans_at d p = List.concat_map live_trans (states_at d p)

let the_trans_at d p =
  match trans_at d p with
  | t :: _ -> t
  | [] -> raise (Position_error (Printf.sprintf "no transition at %s" (pos_str p)))

(* Symbol(delta) as used by Eq. (3): the name a transition stands for. *)
let rec symbol_name (d : transition) =
  match d.sym with
  | E_var x | E_const x | Bvar x | Ty_arrow x | Kappa x | Alpha x -> x
  | E_app | E_if | Goal | Sim -> d.bvar
  | Ty_base -> (
      match the_trans d.children.(0) with Some v -> symbol_name v | None -> "?")
  | Ty_abs _ -> (
      match the_trans d.children.(1) with Some b -> symbol_name b | None -> "?")
  | Prim b -> Rtype.bt_str b
  | Pred e -> Logic.to_string e

let symbol_str = function
  | Prim b -> Rtype.bt_str b
  | Pred e -> "{" ^ Logic.to_string e ^ "}"
  | Bvar x -> x
  | Ty_base -> "tau"
  | Ty_arrow x -> "tau->" ^ x
  | Ty_abs k -> "forall " ^ k
  | Kappa k -> "kappa " ^ k
  | Alpha a -> "alpha " ^ a
  | E_var x -> x
  | E_const c -> c
  | E_app -> "app"
  | E_if -> "if"
  | Goal -> "goal"
  | Sim -> "sim"

let rec constr_str = function
  | C_true -> "true"
  | C_false -> "false"
  | Syn_eq (p, q) -> pos_str p ^ " = " ^ pos_str q
  | Sem_ent (p, q) -> pos_str p ^ " |= " ^ pos_str q
  | C_not c -> "~(" ^ constr_str c ^ ")"
  | C_and l -> "(" ^ String.concat " /\\ " (List.map constr_str l) ^ ")"
  | C_or l -> "(" ^ String.concat " \\/ " (List.map constr_str l) ^ ")"
  | C_subst (th, c) ->
      "["
      ^ String.concat ", " (List.map (fun (p, q) -> pos_str p ^ "/" ^ pos_str q) th)
      ^ "]." ^ constr_str c
  | C_kinst (mk, c) -> "[" ^ String.concat ", " (List.map fst mk) ^ " solved]." ^ constr_str c
  | C_assume (p, b, c) ->
      (if b then "" else "~") ^ pos_str p ^ " ==> " ^ constr_str c

let rec positions acc = function
  | C_true | C_false -> acc
  | Syn_eq (p, q) | Sem_ent (p, q) -> p :: q :: acc
  | C_not c | C_kinst (_, c) -> positions acc c
  | C_and l | C_or l -> List.fold_left positions acc l
  | C_subst (th, c) ->
      positions (List.fold_left (fun acc (p, q) -> p :: q :: acc) acc th) c
  | C_assume (p, _, c) -> positions (p :: acc) c

(* ------------------------------------------------------------------------ *)
(* Denotation [[.]] (Fig. 6), for expression states: the set of lambda_lta
   terms with a successful run.  [sat d] decides  f t_i |= psi  for the
   transition d (its result is cached in d.status by the caller). *)

type term =
  | T_var of string
  | T_const of string
  | T_app of transition * term * term
  | T_if of transition * term * term * term

let rec denote ~(sat : transition -> bool) ~limit (q : state) : term list =
  let out = ref [] and n = ref 0 in
  (try
     List.iter
       (fun d ->
         if !n >= limit then raise Exit;
         List.iter
           (fun t ->
             if !n < limit then (
               out := t :: !out;
               incr n))
           (denote_trans ~sat ~limit d))
       (List.rev (live_trans q))
   with Exit -> ());
  List.rev !out

and denote_trans ~sat ~limit d =
  if not (sat d) then []
  else
    let kid i = denote ~sat ~limit d.children.(i) in
    match d.sym with
    | E_var x -> [ T_var x ]
    | E_const c -> [ T_const c ]
    | E_app ->
        List.concat_map (fun f -> List.map (fun x -> T_app (d, f, x)) (kid 2)) (kid 1)
    | E_if ->
        List.concat_map
          (fun b ->
            List.concat_map (fun t -> List.map (fun e -> T_if (d, b, t, e)) (kid 3)) (kid 2))
          (kid 1)
    | Goal -> kid 1
    | _ -> []

(* ------------------------------------------------------------------------ *)
(* Cycles (Sec. 5, Definitions 6 and 7).  The dependency graph has an edge
   q' -> q whenever q' is an incoming state of a transition targeting q.  A
   constrained transition is well-formed iff every position its constraint
   refers to resolves to an acyclic state. *)

let cyclic_states a : (int, unit) Hashtbl.t =
  (* Tarjan's SCC algorithm over the live part of the automaton *)
  let index = Hashtbl.create 1024 and low = Hashtbl.create 1024 in
  let on_stack = Hashtbl.create 1024 and stack = ref [] and counter = ref 0 in
  let cyclic = Hashtbl.create 16 in
  let succs q =
    (* q' -> q for q' child of a transition into q: successors of q' are the
       targets of the transitions using q' *)
    List.filter_map (fun u -> if u.t_alive then Some u.target else None) q.users
  in
  let rec strong q =
    Hashtbl.replace index q.sid !counter;
    Hashtbl.replace low q.sid !counter;
    incr counter;
    stack := q :: !stack;
    Hashtbl.replace on_stack q.sid ();
    List.iter
      (fun w ->
        if not (Hashtbl.mem index w.sid) then (
          strong w;
          Hashtbl.replace low q.sid (min (Hashtbl.find low q.sid) (Hashtbl.find low w.sid)))
        else if Hashtbl.mem on_stack w.sid then
          Hashtbl.replace low q.sid (min (Hashtbl.find low q.sid) (Hashtbl.find index w.sid)))
      (succs q);
    if Hashtbl.find low q.sid = Hashtbl.find index q.sid then (
      let rec pop acc =
        match !stack with
        | w :: rest ->
            stack := rest;
            Hashtbl.remove on_stack w.sid;
            if w.sid = q.sid then w :: acc else pop (w :: acc)
        | [] -> acc
      in
      let comp = pop [] in
      let self_loop = List.exists (fun w -> w.sid = q.sid) (succs q) in
      if List.length comp > 1 || self_loop then
        List.iter (fun w -> Hashtbl.replace cyclic w.sid ()) comp)
  in
  Hashtbl.iter
    (fun _ q -> if q.alive && not (Hashtbl.mem index q.sid) then strong q)
    a.states;
  cyclic

(* transitions violating Definition 7 (with the offending position) *)
let ill_formed_constraints a =
  let cyc = cyclic_states a in
  let bad = ref [] in
  Hashtbl.iter
    (fun _ q ->
      if q.alive then
        List.iter
          (fun d ->
            List.iter
              (fun p ->
                List.iter
                  (fun q' -> if Hashtbl.mem cyc q'.sid then bad := (d, p) :: !bad)
                  (try states_at d p with Position_error _ -> []))
              (positions [] d.psi))
          (live_trans q))
    a.states;
  (!bad, Hashtbl.length cyc)

(* ------------------------------------------------------------------------ *)
(* sizes *)

let count_live a =
  let ty = ref 0 and ex = ref 0 and tr = ref 0 in
  Hashtbl.iter
    (fun _ q ->
      if q.alive then (
        (match q.kind with Type_state -> incr ty | Expr_state | Final_state -> incr ex);
        tr := !tr + List.length (live_trans q)))
    a.states;
  (!ty, !ex, !tr)
