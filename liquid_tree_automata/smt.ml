(* SMT back end.  Every semantic check of the engine (the semantic intersection
   of Eq. (4), the similarity checks of rule S-trans, the goal check of Q-goal)
   reduces to a validity query
        [[Gamma]] /\ hyps  ==>  goal
   which is discharged by a persistent z3 process speaking SMT-LIB2 on a pipe
   ([z3 -in]).  Queries are cached on their text. *)

open Logic

type answer = Sat | Unsat | Unknown
type validity = Valid | Invalid | Undecided

let z3_cmd = ref "z3"
let timeout_ms = ref 3000

(* Model-based quantifier instantiation.  Every check of the engine is a
   validity check (only "unsat" is used), so MBQI, which serves to find models
   of quantified formulas, only makes failing checks slower; with it off z3
   answers "unknown" once E-matching saturates. *)
let mbqi = ref false
let dump_dir : string option ref = ref None
let tag = ref "other"  (* who asked (for the profile) *)
let profile : out_channel option ref = ref None  (* HEGEL_SMT_PROFILE=<file>: time per query *)
let () =
  match Sys.getenv_opt "HEGEL_SMT_PROFILE" with
  | Some f -> profile := Some (open_out f)
  | None -> ()
let verbose = ref false

(* statistics (Fig. 22: #SMT and SMT(s)) *)
let n_queries = ref 0
let n_cache_hits = ref 0
let time_spent = ref 0.0
let n_unknown = ref 0

let marker = "@@hegel-done@@"

type proc = { ic : in_channel; oc : out_channel }

let proc : proc option ref = ref None
let preamble : string list ref = ref []  (* global declarations, replayed on restart *)
let declared_sorts : (string, unit) Hashtbl.t = Hashtbl.create 32
let declared_funs : (string, unit) Hashtbl.t = Hashtbl.create 64
let cache : (string, answer) Hashtbl.t = Hashtbl.create 8192

let send p s =
  output_string p.oc s;
  flush p.oc

let read_reply p =
  let rec go acc =
    let l = String.trim (input_line p.ic) in
    if l = marker then List.rev acc else go (if l = "" then acc else l :: acc)
  in
  go []

let rec get () =
  match !proc with
  | Some p -> p
  | None ->
      let ic, oc = Unix.open_process (!z3_cmd ^ " -in -smt2") in
      let p = { ic; oc } in
      proc := Some p;
      send p
        (Printf.sprintf
           "(set-option :print-success false)\n\
            (set-option :smt.mbqi %b)\n\
            (set-option :timeout %d)\n"
           !mbqi !timeout_ms);
      List.iter (fun c -> send p (c ^ "\n")) (List.rev !preamble);
      send p (Printf.sprintf "(echo \"%s\")\n" marker);
      (match read_reply p with
      | [] -> ()
      | errs -> prerr_endline ("[smt] preamble: " ^ String.concat " | " errs));
      get ()

let restart () =
  (match !proc with
  | Some p -> ( try ignore (Unix.close_process (p.ic, p.oc)) with _ -> ())
  | None -> ());
  proc := None

let shutdown () =
  match !proc with
  | Some p ->
      (try send p "(exit)\n" with _ -> ());
      restart ()
  | None -> ()

let global cmd =
  preamble := cmd :: !preamble;
  match !proc with Some p -> send p (cmd ^ "\n") | None -> ()

let declare_sort s =
  match s with
  | SInt | SBool -> ()
  | SU name ->
      if not (Hashtbl.mem declared_sorts name) then (
        Hashtbl.add declared_sorts name ();
        global (Printf.sprintf "(declare-sort %s 0)" (smt_sort s)))

let declare_fun name args res =
  if not (Hashtbl.mem declared_funs name) then (
    Hashtbl.add declared_funs name ();
    List.iter declare_sort (res :: args);
    global
      (Printf.sprintf "(declare-fun %s (%s) %s)" (smt_qual name)
         (String.concat " " (List.map smt_sort args))
         (smt_sort res)))

let dump_count = ref 0

let dump text =
  match !dump_dir with
  | None -> ()
  | Some d ->
      incr dump_count;
      let f = Filename.concat d (Printf.sprintf "q%05d.smt2" !dump_count) in
      let oc = open_out f in
      List.iter (fun c -> output_string oc (c ^ "\n")) (List.rev !preamble);
      output_string oc text;
      output_string oc "(check-sat)\n";
      close_out oc

exception Undeclared of string

(* MEASUREMENT (temporary): HEGEL_GOALQ=<file> records the text of every goal-check query *)
let goalq_oc =
  lazy
    (match Sys.getenv_opt "HEGEL_GOALQ" with
    | Some f ->
        let oc = open_out f in
        at_exit (fun () -> close_out oc);
        Some oc
    | None -> None)

(* Check satisfiability of the conjunction of [fs]; [decls] gives the sorts of
   the free program variables. *)
let query_timeout : int option ref = ref None  (* overrides timeout_ms for a query *)

let dedup fs =
  let seen = Hashtbl.create 16 in
  List.filter
    (fun f ->
      if Hashtbl.mem seen f then false
      else (
        Hashtbl.add seen f ();
        true))
    fs

let rec check ~decls fs = Prof.time "smt" (fun () -> check_ ~decls fs)

and check_ ~(decls : (string * sort) list) (fs : expr list) : answer =
  let fs = dedup (List.map (fun f -> simp (one_point (simp f))) fs) in
  if List.mem ff fs then Unsat
  else
    let fs = List.filter (fun f -> f <> tt) fs in
    if fs = [] then Sat
    else
      let free = List.fold_left (fun s f -> SS.union s (fv f)) SS.empty fs in
      let decls =
        SS.elements free
        |> List.map (fun x ->
               match List.assoc_opt x decls with
               | Some s -> (x, s)
               | None -> raise (Undeclared x))
      in
      List.iter (fun (_, s) -> declare_sort s) decls;
      List.iter (fun f -> List.iter declare_sort (binder_sorts f [])) fs;
      let b = Buffer.create 1024 in
      List.iter
        (fun (x, s) ->
          Buffer.add_string b
            (Printf.sprintf "(declare-const %s %s)\n" (smt_var x) (smt_sort s)))
        decls;
      List.iter
        (fun f -> Buffer.add_string b ("(assert " ^ to_smt SS.empty f ^ ")\n"))
        fs;
      (match !query_timeout with
      | Some ms -> Buffer.add_string b (Printf.sprintf "(set-option :timeout %d)\n" ms)
      | None -> ());
      let text = Buffer.contents b in
      match Hashtbl.find_opt cache text with
      | Some a ->
          incr n_cache_hits;
          a
      | None ->
          incr n_queries;
          dump text;
          (match Lazy.force goalq_oc with
          | Some oc when !tag = "goal" -> output_string oc (text ^ "@@END@@\n")
          | _ -> ());
          let t0 = Unix.gettimeofday () in
          let ans =
            try
              let p = get () in
              send p
                ("(push 1)\n" ^ text ^ "(check-sat)\n(pop 1)\n"
                ^ (match !query_timeout with
                  | Some _ -> Printf.sprintf "(set-option :timeout %d)\n" !timeout_ms
                  | None -> "")
                ^ Printf.sprintf "(echo \"%s\")\n" marker);
              let lines = read_reply p in
              if List.mem "unsat" lines then Unsat
              else if List.mem "sat" lines then Sat
              else (
                if lines <> [ "unknown" ] && lines <> [ "timeout" ] then
                  prerr_endline ("[smt] " ^ String.concat " | " lines);
                Unknown)
            with End_of_file | Sys_error _ ->
              prerr_endline "[smt] z3 died; restarting";
              restart ();
              Unknown
          in
          let dt = Unix.gettimeofday () -. t0 in
          time_spent := !time_spent +. dt;
          (match !profile with
          | Some oc ->
              Printf.fprintf oc "%.4f %s %d %s\n" dt
                (match ans with Sat -> "sat" | Unsat -> "unsat" | Unknown -> "unknown")
                (String.length text) !tag
          | None -> ());
          if ans = Unknown then incr n_unknown;
          if !verbose then
            Printf.eprintf "[smt] %s\n%s\n"
              (match ans with Sat -> "sat" | Unsat -> "unsat" | Unknown -> "unknown")
              text;
          Hashtbl.replace cache text ans;
          ans

(* [valid ~decls hyps goal]: is (/\ hyps) => goal valid? *)
let valid ~decls hyps goal =
  let goal = simp goal in
  if goal = tt || List.mem goal hyps then Valid
  else
    match check ~decls (hyps @ [ mk_not goal ]) with
    | Unsat -> Valid
    | Sat -> Invalid
    | Unknown -> Undecided

let satisfiable ~decls fs = check ~decls fs

(* [first_valid ~decls common items]: the index of the first item
   (hyps_j, goal_j) such that  /\ common /\ hyps_j => goal_j  is valid.  The
   common hypotheses are sent once; the items are checked incrementally
   (push/pop), all in one round trip.  Undecided counts as not valid. *)
(* MEASUREMENT: the text (with preamble) and the per-item answers of the last batch *)
let last_batch : (string * string list) ref = ref ("", [])

let rec first_valid ~decls common items = Prof.time "smt_batch" (fun () -> first_valid_ ~decls common items)

and first_valid_ ~(decls : (string * sort) list) (common : expr list)
    (items : (expr list * expr) list) : int option =
  if items = [] then None
  else
    let prep f = simp (one_point (simp f)) in  (* as in [check]: one-point gives the solver triggers *)
    let common = dedup (List.filter (fun f -> f <> tt) (List.map prep common)) in
    let items = List.map (fun (h, g) -> (List.map prep h, prep g)) items in
    let all_fs = common @ List.concat_map (fun (h, g) -> g :: h) items in
    let free = List.fold_left (fun s f -> SS.union s (fv f)) SS.empty all_fs in
    let decls =
      SS.elements free
      |> List.map (fun x ->
             match List.assoc_opt x decls with
             | Some s -> (x, s)
             | None -> raise (Undeclared x))
    in
    List.iter (fun (_, s) -> declare_sort s) decls;
    List.iter (fun f -> List.iter declare_sort (binder_sorts f [])) all_fs;
    let b = Buffer.create 4096 in
    Buffer.add_string b "(push 1)\n";
    (match !query_timeout with
    | Some ms -> Buffer.add_string b (Printf.sprintf "(set-option :timeout %d)\n" ms)
    | None -> ());
    List.iter
      (fun (x, s) ->
        Buffer.add_string b (Printf.sprintf "(declare-const %s %s)\n" (smt_var x) (smt_sort s)))
      decls;
    List.iter (fun f -> Buffer.add_string b ("(assert " ^ to_smt SS.empty f ^ ")\n")) common;
    List.iter
      (fun (h, g) ->
        Buffer.add_string b "(push 1)\n";
        List.iter
          (fun f -> if f <> tt then Buffer.add_string b ("(assert " ^ to_smt SS.empty f ^ ")\n"))
          h;
        Buffer.add_string b ("(assert (not " ^ to_smt SS.empty g ^ "))\n(check-sat)\n(pop 1)\n"))
      items;
    Buffer.add_string b "(pop 1)\n";
    (match !query_timeout with
    | Some _ -> Buffer.add_string b (Printf.sprintf "(set-option :timeout %d)\n" !timeout_ms)
    | None -> ());
    let text = Buffer.contents b in
    let n = List.length items in
    n_queries := !n_queries + n;
    dump text;
    let t0 = Unix.gettimeofday () in
    let answers =
      try
        let p = get () in
        send p (text ^ Printf.sprintf "(echo \"%s\")\n" marker);
        read_reply p
      with End_of_file | Sys_error _ ->
        prerr_endline "[smt] z3 died; restarting";
        restart ();
        []
    in
    let dt = Unix.gettimeofday () -. t0 in
    time_spent := !time_spent +. dt;
    let rec find i = function
      | [] -> None
      | a :: rest -> if a = "unsat" then Some i else find (i + 1) rest
    in
    let answers = List.filter (fun l -> l = "sat" || l = "unsat" || l = "unknown" || l = "timeout") answers in
    last_batch := (String.concat "\n" (List.rev !preamble) ^ "\n" ^ text, answers);
    (match !profile with
    | Some oc ->
        let cnt x = List.length (List.filter (( = ) x) answers) in
        (* per-query answers of the batch: sat (not a subtype), unsat (subtype),
           unknown / timeout *)
        Printf.fprintf oc "%.4f batch%d %d %s sat=%d unsat=%d unknown=%d\n" dt n (String.length text)
          !tag (cnt "sat") (cnt "unsat") (cnt "unknown" + cnt "timeout")
    | None -> ());
    List.iter (fun a -> if a <> "sat" && a <> "unsat" then incr n_unknown) answers;
    find 0 answers
