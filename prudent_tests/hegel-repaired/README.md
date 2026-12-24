# Repaired Hegel benchmarks (LTA, CAV 2026)

Reconstructed specifications for the evaluation of *Liquid Tree Automata* (`LTA.pdf`):

| directory | paper | benchmarks |
|---|---|---|
| [Hoogle+/](Hoogle+/) | RQ1, Fig. 11 / tech-report Fig. 21 | 14 Hoogle+/Hectare queries × 3 refinements = **42** |
| [Cobalt+/](Cobalt+/) | RQ2, Fig. 12 / tech-report Fig. 22 | **9** stateful database queries (Cobalt newsletter + firewall) |

Every `.spec` file is self-contained (its library followed by exactly one `goal`),
is written in the artifact's spec language, and parses with the artifact's own parser
(`specparser/`). [BENCHMARKS.md](BENCHMARKS.md) maps each file to its name in the paper and
gives its description, the original Hoogle+ query, and an intended solution.

The benchmark descriptions come from the technical report (arXiv 2605.13456, §10.14–10.16),
the Hoogle+ queries and I/O examples in `prudent_tests/hegel/Hoogle++/*.ml`, and the Cobalt
notes and expected solutions in `prudent_tests/hegel/Cobalt++/`.

## Layout

```
Hoogle+/*.spec, Cobalt+/*.spec   generated: library + goal (do not edit by hand).
                                 Hoogle+: each benchmark gets a 14-20 component subset of
                                 lib_hoogle.spec -- the counterparts of the 15 components of
                                 the original per-benchmark specs (CORE_LIB in
                                 suite_hoogle.py) plus the components of its family's
                                 solutions and wrong candidates.  Cobalt+: the whole library.
BENCHMARKS.md                    generated index
tools/lib_hoogle.spec            RQ1 components (63 components, 29 qualifiers); library
                                 soundness is checked for all of them
tools/lib_cobalt.spec            shared RQ2 library (30 components, 14 qualifiers)
tools/suite_hoogle.py            RQ1 goals, intended solutions, wrong candidates,
tools/suite_cobalt.py            RQ2 ...      reference semantics of qualifiers/library
tools/specjson.ml, build_specjson.sh   JSON dump of the AST via the artifact's parser
tools/hegel.py                   linter, concrete evaluator, VC generator (z3)
tools/check.py                   regenerates the specs and runs all checks
tools/REPORT.md                  output of the last full check
```

To change a benchmark, edit `tools/lib_*.spec` or `tools/suite_*.py` and rerun the checker;
it rewrites the `.spec` files.

## Checking

```
tools/build_specjson.sh        # needs ocamlfind/ocamlopt only (no menhir, no z3 bindings)
python3 tools/check.py         # needs the z3 binary on PATH; a few minutes
```

For every benchmark the checker establishes:

1. **Parse.** The file parses with the artifact's lexer/parser (unmodified except
   `Pervasives` → `Stdlib` so that it compiles on OCaml 5), and has exactly one goal.
2. **Lint.** All types and qualifiers are declared, qualifier arities and argument/result
   sorts match, every variable is bound, and only constructs the encoder handles are used.
3. **Library soundness.** Each library component's spec is satisfied by a reference
   implementation on random arguments. A mutation test (wrong `rev`, `drop`, `snoc`,
   `remove_central`, `remove` specs) confirms that this check catches errors.
4. **Goal ⇐ intended solution.** The intended solution meets the goal, and every library
   precondition along the way, on random inputs that satisfy the goal's precondition.
5. **Precision.** Every wrong candidate is rejected by the goal on some input: the sibling
   refinements' solutions, the type-only Hoogle+ solution, and hand-written near misses.
   The 4 exceptions are legitimate and reported as expected (see *Open questions*).
6. **Derivability.** The intended solution type-checks against the **library specifications
   only** (z3, with a vacuity guard on every path). So the refinement-typed search space
   that Hegel explores contains a solution. All 166 wrong candidates fail this check.

Steps 3–5 are bounded testing (quantifiers are evaluated over finite domains), not proofs;
step 6 is a proof modulo z3.

## Spec-language facts the specs rely on (from the artifact's parser)

These caused most of the breakage in the old specs:

* **Comments cannot contain text.** The comment lexer only accepts whitespace and `"`, so
  `(* any word *)` is a lexing error. The specs therefore carry no comments; documentation
  lives here and in `BENCHMARKS.md`.
* **Binary operators have no precedence and associate to the right.** `A /\ B => C` means
  `A /\ (B => C)`, and `x -- 1 -- 2` means `x - (1 - 2)`. Every goal is fully parenthesised
  and only adds on the right of `--`.
* `-` is set difference; integer subtraction is `--`. There is no `<`, `<=` or `>=` in
  predicates: write `not (a > b)`. Negative literals do not lex.
* **Qualifier arguments must be identifiers.** `nth (l, 0)`, `nth (l, i + 1)` and
  `ppr1 (pnth (v, i))` do not parse. The specs bind them definitionally:
  `\(k : int). k == i + 1 => nth (v, k) == ...`.
* `==` is integer equality; `=` is equality at any sort; `[x = y]`, `[x = true]` and
  `[x > y]` are the base-predicate forms. `exists (x : t). p` is available.
* A refinement must use its value variable (`l2 : {v : [int] | llen (v) == llen (l1)}`), not
  the parameter's own name.
* Every type spec whose name starts with `goal` is a goal, and all of them are added to
  gamma under the single name `goal`. One goal per file avoids the collision; select with `-g 0`.
* Abstract refinements are written `(p) map : (f : (x : int) -> {v : int | p (x, v) = true}) -> ...`,
  and `p` is also declared as a qualifier for its sort.

## Modelling conventions

* **Lists are described by index.** `llen`/`nth` (and `plen`/`pnth`, `slen`/`snth`,
  `fnlen`/`fnth`) give exact characterisations, so goals pin down the intended function
  rather than a few shape facts. Membership (`lmem`) is used only where the query is about
  membership (ContainsEdge, ApplyNInv).
* **Polymorphic Hoogle+ types are instantiated at `Int`**, as in the original specs. This is
  why there are monomorphic duplicates such as `rev`/`prev`.
* **Pairs** are abstract types with projection qualifiers: `plist` (`fst`/`snd`),
  `ipair` (`ppr1`/`ppr2`), `spair` (`sfst`/`ssnd`); `rpair` and `fwstate` in RQ2.
* **Higher-order query arguments** have functional refinements over dedicated qualifiers:
  `f : (x : int) -> {v : int | v == fapp (x)}`, likewise `g`/`gapp` and the predicate
  `pr`/`papp`. Library HOFs (`map`, `filter`, `compose`) are typed with abstract
  refinements, which the checker instantiates at each call. Iteration (ApplyNAdd) uses
  `fiter (n, x) = fⁿ(x)`, which is tied to the query's `f` through `applyN`.
* **Lists of functions** (ApplyList) are defunctionalised: sort `fn`, with `apply (h, x)`.
* **RQ2** threads the database explicitly. Each state-changing operation states what it
  changes *and* a frame condition: other records, users' promotion/e-mail flags, and article
  lists are unchanged. Without frames, preservation goals cannot be proved.

## Interpretation decisions and open questions

The paper gives a one-line description per benchmark, so some readings had to be chosen.
These choices are the parts most worth a second look:

1. **Nth1** ("swap i and j indexes in l") is read as `l ++ [l!!i, l!!j]`, which is what the
   Hoogle+ I/O examples and the old `nth.spec` goal say. **Nth2** is
   `reverse (l ++ [l!!i, l!!j])`; **Nth3** is `l ++ [l!!j + 1, l!!i + 1]`.
2. **LookRange1–3** return a *key* (lookup of `k` among the values, as in the Hoogle+ failing
   examples and the old goals, result type `a`). The fallback returns the key of the last or
   first pair, although Fig. 21 says "value". **LookRange1** requires `k` to occur, so it
   legitimately accepts the LookRange2/3 solutions.
3. **MapDouble3** ("composition (f . g) applied on l") is extensionally equal to
   **MapDouble2** (`map f . map g`). The goals are phrased differently (existential
   composition vs. nested map), but no refinement can tell the two programs apart. If the
   paper meant something else, this benchmark needs a new reading.
4. **SplitStr3** ("append c in the second projection") is read as `break (== c) s`: c moves
   from the end of the first component to the front of the second.
5. **SplitAt1** is the paper's motivating query: `(take x l, drop y l)` with `x <= y`. The
   solution is the one in Fig. 1(c). The preconditions of SplitAt2/3 were chosen to make the
   `drop`s total.
6. **ApplyNInv1–3** are precise up to membership (plus a length bound). Order and
   multiplicity after `filter` cannot be expressed soundly with abstract refinements without
   a counting qualifier.
7. **ApplyList3** ("apply all f ∈ fl in sequence") is `fl <*> [s]`, i.e. `map ($ s) fl`,
   matching the successful Hoogle+ example.
8. **RQ2 libraries are reconstructions.** The protocol follows the Cobalt++ notes and Fig. 23.
   Intended solutions make 6–27 calls in total (4–11 on the longest path) with 1–9
   conditionals. Fig. 22 reports 14–33 calls, so the original library was probably
   finer-grained.
9. The paper text says "eight" RQ2 queries, but Fig. 22 and the run script have nine. All
   nine are included.

None of these specs has been run through Hegel itself: the LTA engine is not in this
checkout (the synthesizer in `synthesis/` is the older Prudent pipeline). Once it is
restored, two things need confirming: that it instantiates `(p)`-abstract refinements, and
that it handles `exists` in library postconditions (`map`, `compose`, `has_sub`).

## Defects in the original specs that this replaces

* 8 of 26 Hoogle+ files do not parse: `goal p :` syntax, several goals per file, missing
  `;`, a stray text comment.
* Several files are copies with the wrong goal: `map.spec`, `splitStr.spec` and
  `appendN.spec` carry the Nth goal (with `+3`, `+2` and `+5`). FWInsCons, FWInsert, NLRemove
  and NLRRemove share one NL goal.
* Unsound library specs: `rev` has `pen (v) == lsnd (v)`, `init` has
  `llen (v) == llen (v) -- 1`, `combine` has `pllen` applied to `[int]`, and `lhd (append ..)`
  is unguarded for empty lists.
* Undeclared qualifiers and types (`mem`, `len`, `ord`, `sndlist`, `user`, type `a`),
  arity errors (`subscribed (v, n, u)` declared unary), refinements that refer to their own
  parameter, and goals silently mis-parsed through right-associativity, e.g. the old splitAt
  goal.
