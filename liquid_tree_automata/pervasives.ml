(* Compatibility shim.  OCaml >= 5 removed the [Pervasives] module, but the
   menhir-generated specparser/specParser.ml still refers to [Pervasives.stderr].
   On OCaml 4.x the stdlib's own Stdlib.Pervasives is found first and this file
   is unused. *)
include Stdlib
