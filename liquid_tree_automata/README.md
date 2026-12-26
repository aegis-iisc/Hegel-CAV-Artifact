# Hegel: synthesis with Liquid Tree Automata

This is a reconstruction of the Hegel synthesis engine from the paper *Liquid Tree Automata* (CAV 2026, `LTA.pdf`) and its tech report (arXiv 2605.13456). The entry point is `main/hegel.ml`, and the engine lives in this directory.

## Build and run

```
./build_hegel.sh                       # creates ./hegel.native (and ./hegel)
./hegel.native [options] file.spec
```

**Requirements**
- OCaml 4.13 or 5.x, with `ocamlfind`, `ocamlbuild`, `str` and `unix`.
- The `z3` executable on the PATH. The engine talks SMT-LIB2 to `z3 -in` and needs no OCaml z3 bindings.

Tested with OCaml 5.4.0 and 4.13.1, and z3 4.8.12. If `_build/` was produced by a different compiler, run `ocamlbuild -clean` first.

**Options**

| option | meaning |
|---|---|
| `-k n` | bound on the size of terms (library calls), default 5 |
| `-ifdepth n` / `-nested n` | maximal nesting of conditionals, default 4. The nesting is deepened iteratively (0, 1, …, n); `-noiter` disables the deepening. |
| `-splits n` | conditions tried per scope and level, default 2 |
| `-noprune` | Hegel(-P): no Prune (constraints are checked only on candidate solutions) |
| `-nosim` | Hegel(-S): no Similarity or Minimize |
| `-noreduce` | Hegel(-All) |
| `-nogoal` | turn off goal-directed search (not in the paper, see below) |
| `-timeout s` | default 180 (the paper's 3 minutes) |
| `-smt-timeout ms` | per query, default 3000 |
| `-sim-cap n` | similarity candidates per new term, default 10 |
| `-sim-smt-timeout ms` | timeout of a similarity query, default 20 |
| `-mbqi` / `-nombqi` | z3 model-based quantifier instantiation (default off) |
| `-g name\|i` | only one goal |
| `-o file` | append results to `file` |
| `-show` | print the elaborated library |
| `-v`, `-v -v` | trace levels, splits and merges |
| `-smt-dump dir` | write every SMT query to `dir` |
| `-bi -cdcl -effect` | accepted and ignored, for compatibility with `run_full_hegel.py` |

**Output for each goal**
- The program in A-normal form (OCaml syntax).
- The same program as an s-expression `(let x (f a b) body)` / `(if c e1 e2)`, which is the format read by `prudent_tests/hegel-repaired/tools`.
- One line with the measures of Fig. 22:

| measure | meaning |
|---|---|
| T | synthesis time |
| #C | library calls in the solution |
| #B | branches |
| #R | transitions removed by Prune or Minimize |
| #SMT | SMT queries |
| SMT(s) | time spent in SMT |
| \|Q\| | states created |
| \|Q\|min | live states at the end |

With `-v`, it also prints the number of constraints that violate Definition 7 and the number of cyclic states (Definition 6).

## Paper → code

| Paper | Code |
|---|---|
| Def. 1–2, Fig. 5: LTA, positions, constraints `true \| false \| p=p \| p⊨p \| ¬ \| ∧ \| ∨ \| θ.ψ` | `lta.ml` (`constr`, `transition`, `automaton`) |
| Def. 5 `q▶p`, `δ▶p`; Eq. 3 `Symbol(δ)` | `Lta.states_at`, `Lta.symbol_name` |
| Fig. 6 denotation ⟦q⟧, normalization of δ⊥ | `Lta.denote`, `Lta.kill_trans/kill_state` |
| Defs. 6–7: cycles, well-formed constraints | `Lta.cyclic_states`, `Lta.ill_formed_constraints` |
| λ_lta refinement types, abstract refinements | `rtype.ml`, `logic.ml` |
| WF rules (wf-prim, wf-pred, wf-var, wf-base, wf-arrow, WF-ABS-Q) | `Construction.wf_*` (hash-consed type sub-automata) |
| Q-goal | `Construction.q_goal` |
| e-var, e-const | `Construction.e_var` |
| e-app with e-α, e-κ, e-τ-shape, e-infer (Sec. 10.6) | `Construction.app_parts`, `e_app`, `solve_kappa` |
| e-if | `Construction.e_if` |
| SubType (Eq. 1) | `Construction.subtype` |
| ⊨ for transitions; ⊓Syntax (p-syn-eq); ⊓Semantics, Eq. 4 (p-sem-ent) | `Satisfy.eval`, `Satisfy.syn_equal` |
| Relation R(A, Γ), Fig. 20 (RQ-Var, RQ-Const, RΔ-GEN, R-FINAL, R-TERM) and ⟦Γ⟧ | `gammaRel.ml` |
| Prune (p-trans) | `Reduction.prune_transition` |
| Similarity (s-trans, s-eq) | `Reduction.similar`, `LtaSynthesis.similarity` |
| Minimize (m-trans, m-lta) | `Reduction.m_trans`, `Reduction.minimize` |
| Algorithm 1: LTASynthesize, Enumerate, NEmpty | `LtaSynthesis.lta_synthesize`, `enumerate`, `nempty` |
| Sec. 10.5: ANF, binding variable v_δ, type child at position 0, alpha-renamed library | `Construction.fresh_bvar`, `SpecFront.elaborate`, `LtaSynthesis.build_ir` |
| Termination: memoized pruned transitions | per-scope memo `(q_f, q_a) ↦ valid \| failed` in `LtaSynthesis.app` |
| SMT | `smt.ml`: a persistent z3 process with a query cache |

## Where the paper leaves choices open (and what this engine does)

1. **Size bound.** k bounds the *size* of terms (Sec. 3.1, "a bound on the size of the terms k"): the number of library calls of the ANF term, with a shared call counted once and a partial application passed as an argument counting as one call. Iteration n of Enumerate creates the terms of size exactly n. Application is curried (e-app is unary), so partial applications exist and serve as higher-order arguments.

2. **States denote sets of terms.** e-app creates a target state for each pair (q_f, q_a). Minimize then works on these states:
   - a new transition whose type is a supertype of an existing visible transition's type is removed (m-trans keeps the most specific one);
   - when the two types are equivalent, the new transition becomes an alternative of the existing state.

   Type sub-automata are hash-consed, so the positions below `type` resolve to single transitions, and constraints refer only to acyclic states (Def. 7).

3. **θ in e-app.** The two versions of the paper attach θ = [q_a▶ε / q_f▶in] to different conjuncts. Here θ is applied to both SubType conjuncts. A transition's constraint is checked in the environment of its incoming states (RΔ-GEN without its own v_δ).

4. **E-if.** Its notation is read as an implication under the assumption q_b = true, respectively q_b = false (`C_assume`).

5. **Order of work inside one iteration.**
   - Transition and Prune run on each new pair. p-trans is applied eagerly, which is a valid order for the rules of Fig. 9, and pruned pairs are memoized (Sec. 10.10).
   - NEmpty runs on each new term of the query's base type as soon as it is created.
   - Similarity and Minimize run only when the iteration has found no solution. This gives the same result, because NEmpty(A) ≠ ∅ iff NEmpty(A_min) ≠ ∅: m-trans only removes a term in favour of a more specific one.
   - Terms of size k are never arguments, so they are never compared.

6. **Irrelevant code (part of Prune).** Two lower bounds are computed once from the library:
   - prod(t): the number of calls needed to build a value of type t;
   - dist_arg(t): the number of calls needed to turn an argument of type t into a value of the query's type, including the cost of the consumer's other arguments.

   A head is expanded at size n only if n + dist(result) ≤ k. A term of size s is offered as an argument, and compared by Similarity, only if s + dist_arg(t) ≤ k. While conditionals are allowed, booleans count as reachable conditions.

7. **Similarity candidates.**
   - Candidates come from an index keyed by (base type, query arguments used), smallest first, at most `-sim-cap` (default 10).
   - The check SubType(δj▶type, δi▶type) for base types is sent to z3 incrementally: the environment of δi is sent once, then each candidate is checked with push/pop, all in one round trip.
   - Query arguments get the T-Var selfified type {v | φ ∧ v = x}, so two distinct arguments are never merged (nth1 needs both x and y). They are never removed.
   - Merging is sound, because Γ only knows v_δ through its type. Like the paper's Example 1 it is incomplete.

8. **SMT.** Every check is a validity check: only `unsat` is used, and anything else means "does not hold". z3 runs with model-based quantifier instantiation off by default (`-mbqi` turns it on). Failing checks then return `unknown` as soon as E-matching saturates, instead of z3 searching for a model of the quantified facts; this is 5-6× faster on the list benchmarks. Similarity queries get a short timeout (`-sim-smt-timeout`, 20 ms), and an undecided check means "not similar".

9. **Scopes for conditionals.** The branches of an `if` are sub-automata built in a scope whose environment contains the branch condition (T-If).
   - A boolean term is used for an e-if only when it decides an obligation that failed in the enclosing scope: a precondition, or the part of the goal that a candidate misses.
   - The two branch scopes re-run the iterations done so far.
   - The `if` transition is added once both branches have a solution.
   - Conditionals are produced in tail position, with the nesting deepened iteratively (`-ifdepth`).

10. **Abstract refinements** (`(p) map : …`) are solved in e-infer by the strongest solution: the actual argument's refinement, renamed to the formal's parameters (Sec. 10.6).

11. **Library alpha-renaming.** Every library type is freshened (`name#n`). The goal keeps its parameter names.

## Goal-directed search (not in the paper)

`abstraction.ml` adds a measure abstraction. It is on by default; `-nogoal` turns it off.

**What the abstraction is**
- Each base-typed term gets an abstract value: for each measure of its type, an affine expression over the inputs, when its refinement fixes one.
  - Measures are the value of an int term, and every unary int qualifier of a list or other type (`llen` for `[int]`).
  - Example: `snoc (snoc z t1) t3` has `llen = llen(z) + 2`.
- Values are read off the equalities in the head's result type, with the formals replaced by the arguments' abstract values.
- Transfers are memoized on the head and the arguments' abstract values, so this costs no SMT query per term.
- The goal's measures are read off the goal type the same way.

**Elements**
- For a content qualifier `q : t -> int -> int` (`nth` on `[int]`), a list term also records its elements `q(v, p)` at a few probe positions p.
- The probes are:
  - position 0;
  - the int inputs;
  - the ground positions the goal mentions (`llen z`, `llen z + 1` for nth1);
  - the term's own last position.
- An element is found by evaluating the clauses of the head's result type at p:
  - a clause `forall i. guard(i) => q(v, f(i)) = rhs(i)` applies when the precondition entails its guard at p (one SMT query per distinct guard, memoized);
  - its right-hand side is evaluated in the arguments (recursively for `q(arg, e)`);
  - an input list's element is the opaque atom `q(z, p)`.
- Int results such as `hd l` or `index l i` get their value from the argument's elements.
- The goal's elements at the probes come from instantiating its clauses there. These are necessary conditions.
- On nth1, 20.6k element values matched concrete evaluation with no violation.

**How it is used** (r = k − n is the number of calls left after a term of size n)
- **r = 0:** a term whose measures cannot match the goal's for some input that satisfies the precondition is never goal-checked. At size k it is not built at all.
- **r = 1:** at size k − 1, a term is built only if one more call can reach the goal's measures. The call's other arguments are inputs, constants, the term's own subterms, or functional arguments.
- **Similarity:**
  - Candidates are indexed by (base type, query arguments used, abstract value), so equivalent terms share a bucket.
  - Candidates whose abstract values differ are not compared.
  - A new term is compared only if its abstract value is informative: an int with a known value, or a list with at least two known elements. On nth1 such comparisons merge 44–91% of the time, the others 6–19%.

**Soundness**
- Each decision "these measures differ for some input" is one SMT query on the precondition, memoized per difference.
- Both tests are necessary conditions, so the search stays complete for k. This assumes every component's postcondition is satisfiable for every argument that satisfies its precondition.
- Skipping a similarity comparison only keeps both terms.
- Pruning is active only in rounds without conditionals. In a branch, the path condition strengthens the precondition, and failed goal checks are the demands that create conditionals. The similarity filter applies in every round.

**Output:** one extra line counting the skipped goal checks, terms not built at size k and k − 1, skipped similarity candidates, and the SMT queries spent on the abstraction.

**Measured on nth1** (k = 5, five-minute limit)

| | before | with `abstraction.ml` |
|---|---|---|
| nth1 | 64 s, 95.7k SMT queries | 12 s, 22k |
| nth2 | timeout | 160 s |

On nth1, 18.6k abstract measures matched concrete evaluation on random inputs, with no violation.

## Profiling

- `HEGEL_SMT_PROFILE=<file>` writes one line per SMT query: time, answer, size, and which step asked (prune / sim / goal / demand).
- `HEGEL_PROF=1` prints cumulative times of the main steps at exit.
- `HEGEL_SUMMARIES=<file>` writes, for each new base-typed term: its summary (argument environment and type), its expression, and its abstract value. `HEGEL_GOALQ=<file>` writes the text of every goal-check query. `HEGEL_SIMLOG=<dir>` logs every similarity pair (new term, candidate, z3 answer) to `<dir>/pairs.tsv` and the text of each batch to `<dir>/b<n>.smt2`. These are measurement aids.
- For batched similarity queries, `HEGEL_SMT_PROFILE` also records the answer of each query in the batch (`sat=`, `unsat=`, `unknown=`).

## Toy examples (`examples/`)

These are smoke tests only. The spec lexer does not allow comments, so they are described here.

| file | exercises | result |
|---|---|---|
| `inc2.spec` | straight-line arithmetic | `(let t1 (inc n) (inc t1))` |
| `example1.spec` | Example 1: x:{x ≥ 0} vs y:int, a precondition (Prune) | `(replicate nonneg z)` |
| `nth.spec` | preconditions, the identity of query arguments | `(let t1 (index z x) (snoc z t1))` |
| `max.spec` | e-if demanded by the goal | `(let t1 (gt a b) (if t1 a b))` |
| `safehead.spec` | e-if demanded by a precondition (`hd`) | `(let t1 (null l) (if t1 d (hd l)))` |
| `sign.spec` | nested conditionals | `(let t1 (gt zero x) (if t1 mone (let t2 (gt one x) (if t2 zero one))))` |
| `mapinc.spec` | higher-order argument, abstract refinement (e-infer) | `(map inc l)` |
| `mapplus.spec` | partial application as an argument | `(let t1 (plus n) (map t1 l))` |

All eight are solved in under 0.1 s in each mode: default, `-noprune`, `-nosim` and `-noreduce`.
