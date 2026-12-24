#!/bin/bash
# Build the Hegel synthesis engine (main/hegel.ml + liquid_tree_automata/).
# Needs OCaml (4.13 or 5.x) with ocamlfind/ocamlbuild, and the z3 executable on
# the PATH (the engine talks to z3 through SMT-LIB2; no OCaml z3 bindings).
set -e
cd "$(dirname "$0")"
ocamlbuild -no-hygiene -use-ocamlfind -pkgs str,unix \
  -I speclang -I specparser -I liquid_tree_automata \
  main/hegel.native
ln -sf hegel.native hegel
