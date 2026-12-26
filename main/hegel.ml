(* Hegel: type-guided synthesis with Liquid Tree Automata.

     hegel [options] <file.spec>

   The specification file uses the artifact's spec language (the same syntax
   as prudent_tests/): qualifiers, library components with refinement types,
   and one or more queries whose names start with "goal".  For each query the
   engine runs LTASynthesize (Algorithm 1, liquid_tree_automata/ltaSynthesis.ml)
   and prints the synthesized program (A-normal form), the same program as an
   s-expression (the format of prudent_tests/hegel-repaired/tools), and the
   statistics reported in the paper (Fig. 22):

     T       synthesis time (s)
     #C      library calls in the solution        #B  branches (conditionals)
     #R      transitions removed by Prune / Minimize
     #SMT    SMT queries                          SMT(s)  time spent in SMT
     |Q|     states created                       |Q|min  states after reduction

   Options mirror the RQ3 ablations: -noprune is Hegel(-P), -nosim is
   Hegel(-S), and both together give Hegel(-All). *)

let usage =
  "hegel [options] <file.spec>\n\
   Synthesis with Liquid Tree Automata (Algorithm 1).\n\
   Options:"

let () =
  let file = ref None in
  let k = ref LtaSynthesis.default_config.LtaSynthesis.k in
  let max_if = ref LtaSynthesis.default_config.LtaSynthesis.max_if in
  let splits = ref LtaSynthesis.default_config.LtaSynthesis.splits in
  let prune = ref true and sim = ref true and iter_if = ref true and gd = ref true in
  let sim_cap = ref LtaSynthesis.default_config.LtaSynthesis.sim_cap in
  let timeout = ref LtaSynthesis.default_config.LtaSynthesis.timeout in
  let verbose = ref 0 in
  let goal_sel = ref None in
  let out = ref None in
  let show_spec = ref false in
  let spec_list =
    [
      ("-k", Arg.Set_int k, "<n> bound on the depth of terms (library calls), default 5");
      ("-ifdepth", Arg.Set_int max_if, "<n> maximal nesting of conditionals, default 4");
      ("-nested", Arg.Set_int max_if, "<n> same as -ifdepth (Prudent's flag)");
      ("-splits", Arg.Set_int splits, "<n> conditions tried per scope and level, default 2");
      ("-noiter", Arg.Clear iter_if, " do not deepen the conditional nesting iteratively");
      ("-noprune", Arg.Clear prune, " disable Prune (Hegel(-P))");
      ("-nosim", Arg.Clear sim, " disable Similarity and Minimize (Hegel(-S))");
      ( "-noreduce",
        Arg.Unit
          (fun () ->
            prune := false;
            sim := false),
        " disable all reductions (Hegel(-All))" );
      ( "-nogoal",
        Arg.Clear gd,
        " disable the goal-directed measure abstraction (not in the paper)" );
      ("-sim-cap", Arg.Set_int sim_cap, "<n> similarity candidates per new term, default 10");
      ("-timeout", Arg.Set_float timeout, "<s> timeout in seconds, default 180");
      ("-smt-timeout", Arg.Set_int Smt.timeout_ms, "<ms> timeout of one SMT query, default 3000");
      ( "-sim-smt-timeout",
        Arg.Set_int Reduction.sim_timeout_ms,
        "<ms> timeout of one Similarity query (undecided = not similar), default 20" );
      ("-mbqi", Arg.Set Smt.mbqi, " (default off) enable z3's model-based quantifier instantiation");
      ("-nombqi", Arg.Clear Smt.mbqi, " disable z3's model-based quantifier instantiation");
      ("-z3", Arg.Set_string Smt.z3_cmd, "<cmd> the z3 executable, default z3");
      ( "-smt-dump",
        Arg.String (fun d -> Smt.dump_dir := Some d),
        "<dir> write every SMT query to <dir>" );
      ("-g", Arg.String (fun g -> goal_sel := Some g), "<name|n> synthesize only this goal");
      ("-o", Arg.String (fun f -> out := Some f), "<file> also append the results to <file>");
      ("-show", Arg.Set show_spec, " print the elaborated library and queries");
      ("-v", Arg.Unit (fun () -> incr verbose), " verbose (repeat for more)");
      ("-bi", Arg.Unit ignore, " accepted for compatibility (ignored)");
      ("-cdcl", Arg.Unit ignore, " accepted for compatibility (ignored)");
      ("-effect", Arg.Unit ignore, " accepted for compatibility (ignored)");
    ]
  in
  Arg.parse spec_list (fun f -> file := Some f) usage;
  let file =
    match !file with
    | Some f -> f
    | None ->
        Arg.usage spec_list usage;
        exit 2
  in
  let spec =
    try SpecFront.load file with
    | SpecFront.Parse_error m ->
        prerr_endline m;
        exit 2
    | SpecFront.Unsupported m ->
        Printf.eprintf "%s: unsupported construct: %s\n" file m;
        exit 2
  in
  if spec.SpecFront.goals = [] then (
    Printf.eprintf "%s: no query (a type spec named goal...)\n" file;
    exit 2);
  if !show_spec then (
    List.iter
      (fun (c : SpecFront.component) ->
        Printf.printf "  %s : %s\n" c.SpecFront.cname (Rtype.schema_to_string c.SpecFront.schema))
      spec.SpecFront.components;
    List.iter (fun (g, t) -> Printf.printf "  %s : %s\n" g (Rtype.to_string t)) spec.SpecFront.goals);
  let goals =
    match !goal_sel with
    | None -> spec.SpecFront.goals
    | Some g -> (
        match int_of_string_opt g with
        | Some n -> [ List.nth spec.SpecFront.goals n ]
        | None -> List.filter (fun (name, _) -> name = g) spec.SpecFront.goals)
  in
  let cfg =
    {
      LtaSynthesis.k = !k;
      max_if = !max_if;
      splits = !splits;
      prune = !prune;
      similarity = !sim;
      sim_cap = !sim_cap;
      timeout = !timeout;
      iterative_if = !iter_if;
      goal_directed = !gd;
      verbose = !verbose;
    }
  in
  let oc_out = Option.map (fun f -> open_out_gen [ Open_append; Open_creat ] 0o644 f) !out in
  let emit s =
    print_string s;
    Option.iter (fun oc -> output_string oc s) oc_out
  in
  let all_ok = ref true in
  List.iter
    (fun (gname, gty) ->
      emit (Printf.sprintf "=== %s : %s\n" gname (Rtype.to_string gty));
      Reduction.n_pruned := 0;
      Reduction.n_merged := 0;
      let q0 = !Smt.n_queries and t0 = !Smt.time_spent in
      let r =
        try LtaSynthesis.synthesize cfg spec gty
        with SpecFront.Unsupported m ->
          Printf.eprintf "unsupported: %s\n" m;
          exit 2
      in
      let s = r.LtaSynthesis.stats in
      (match r.LtaSynthesis.program with
      | Some (ml, sx, nc, nb) ->
          emit (Printf.sprintf "Solution:\n%s\n" ml);
          emit (Printf.sprintf "S-expr: %s\n" sx);
          emit
            (Printf.sprintf "T=%.2fs  #C=%d  #B=%d  #R=%d  #SMT=%d  SMT(s)=%.2f  |Q|=%d  |Q|min=%d\n"
               s.LtaSynthesis.st_time nc nb s.LtaSynthesis.st_removed (!Smt.n_queries - q0)
               (!Smt.time_spent -. t0) s.LtaSynthesis.st_states_created
               s.LtaSynthesis.st_states_live)
      | None ->
          all_ok := false;
          emit
            (Printf.sprintf "%s\n"
               (if r.LtaSynthesis.timed_out then "Timeout" else "No solution (bottom) within the bounds"));
          emit
            (Printf.sprintf "T=%.2fs  #R=%d  #SMT=%d  SMT(s)=%.2f  |Q|=%d  |Q|min=%d\n"
               s.LtaSynthesis.st_time s.LtaSynthesis.st_removed (!Smt.n_queries - q0)
               (!Smt.time_spent -. t0) s.LtaSynthesis.st_states_created
               s.LtaSynthesis.st_states_live));
      if !gd then
        emit
          (Printf.sprintf
             "goal-directed: skipped goal checks %d, not built %d (size k) + %d (size k-1), \
              similarity candidates skipped %d, SMT %d\n"
             !LtaSynthesis.n_gd_goal !LtaSynthesis.n_gd_prune0 !LtaSynthesis.n_gd_prune1
             !LtaSynthesis.n_gd_sim !Abstraction.n_queries);
      if !verbose > 0 then
        Printf.eprintf
          "  levels %d, transitions created %d / live %d, pruned %d, merged %d, scopes %d, \
           if-nesting %d, ill-formed constraints (Def. 7) %d, cyclic states %d, SMT cache hits \
           %d, unknown %d\n%!"
          s.LtaSynthesis.st_levels s.LtaSynthesis.st_trans_created s.LtaSynthesis.st_trans_live
          s.LtaSynthesis.st_pruned s.LtaSynthesis.st_merged s.LtaSynthesis.st_scopes
          s.LtaSynthesis.st_max_if s.LtaSynthesis.st_ill_formed s.LtaSynthesis.st_cyclic
          !Smt.n_cache_hits !Smt.n_unknown;
      flush stdout)
    goals;
  Option.iter close_out oc_out;
  Smt.shutdown ();
  exit (if !all_ok then 0 else 1)
