#!/usr/bin/env bash
# Builds tools/specjson: a JSON dumper that uses the artifact's *own* spec lexer
# and parser (specparser/specLexer.ml, specparser/specParser.ml) unmodified, except
# that the menhir-generated parser's reference to the removed `Pervasives` module is
# rewritten to `Stdlib` so that it compiles on OCaml >= 5.
# Requires: ocamlfind + ocamlopt (any OCaml >= 4.08). No menhir / z3 bindings needed.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"          # artifact root
BUILD="${BUILD_DIR:-$HERE/_build}"
mkdir -p "$BUILD"
cp "$ROOT/applicativemap.ml" "$ROOT/vector.ml" "$ROOT/speclang/specLang.ml" \
   "$ROOT/specparser/specParser.mli" "$ROOT/specparser/specLexer.ml" "$BUILD/"
sed 's/Pervasives\./Stdlib./g' "$ROOT/specparser/specParser.ml" > "$BUILD/specParser.ml"
cp "$HERE/specjson.ml" "$BUILD/"
cd "$BUILD"
ocamlfind ocamlopt -w -a -package str,unix -linkpkg \
  applicativemap.ml vector.ml specLang.ml specParser.mli specParser.ml specLexer.ml \
  specjson.ml -o "$HERE/specjson"
echo "built $HERE/specjson"
