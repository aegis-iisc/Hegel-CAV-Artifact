(* Cumulative wall-clock timers for the engine's main steps; enabled by the
   environment variable HEGEL_PROF (printed to stderr at exit). *)

let enabled = Sys.getenv_opt "HEGEL_PROF" <> None
let tbl : (string, float ref * int ref) Hashtbl.t = Hashtbl.create 16

let time name f =
  if not enabled then f ()
  else
    let t0 = Unix.gettimeofday () in
    let finish () =
      let dt = Unix.gettimeofday () -. t0 in
      let t, n =
        match Hashtbl.find_opt tbl name with
        | Some x -> x
        | None ->
            let x = (ref 0., ref 0) in
            Hashtbl.replace tbl name x;
            x
      in
      t := !t +. dt;
      incr n
    in
    match f () with
    | r ->
        finish ();
        r
    | exception e ->
        finish ();
        raise e

let report () =
  if enabled then
    Hashtbl.fold (fun k (t, n) acc -> (k, !t, !n) :: acc) tbl []
    |> List.sort (fun (_, a, _) (_, b, _) -> compare b a)
    |> List.iter (fun (k, t, n) -> Printf.eprintf "[prof] %-22s %8.2fs %9d calls\n" k t n)

let () = at_exit report
