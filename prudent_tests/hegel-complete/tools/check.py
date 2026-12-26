#!/usr/bin/env python3
"""Generate and check the repaired Hegel benchmarks.

    python3 tools/check.py [--suite hoogle|cobalt|all] [--only NAME] [--tests N]
                           [--no-z3] [--no-write]

For every suite:
  1. writes <suite>/<bench>.spec  = shared library (tools/lib_*.spec) + the goal;
  2. parses every spec with the artifact's own parser (tools/specjson) and lints it
     (declared types/qualifiers, arities, sorts, bound variables, one goal per file);
  3. LIBRARY SOUNDNESS: every library component's reference implementation is run on
     random arguments satisfying its precondition and must satisfy its postcondition;
  4. GOAL vs INTENDED SOLUTION: the intended solution must satisfy the goal on random
     inputs satisfying the goal's precondition (and respect every library precondition);
  5. PRECISION: every wrong candidate (hand-written + the solutions of the sibling
     variants) must be rejected by the goal on some input;
  6. DERIVABILITY (z3): the intended solution must type-check against the *library
     specifications only* -- i.e. Hegel's search space contains it.
A summary is written to tools/REPORT.md.
"""

import argparse
import importlib
import os
import random
import re
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hegel  # noqa: E402
from hegel import Base, Arrow, Pool, ev_pred, parse_sexpr, run_solution, Precondition  # noqa: E402

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
SUITES = {"hoogle": "suite_hoogle", "cobalt": "suite_cobalt"}


COMP_RE = re.compile(r"^(\([^)]*\)\s*)?([A-Za-z_][A-Za-z0-9_]*)\s*:")


def lib_blocks(suite):
    """Split the shared library into its header (types, qualifiers) and its
    components, in file order: [(name or None, text)]."""
    text = open(os.path.join(TOOLS, suite.LIB)).read()
    out = []
    for blk in re.split(r"\n\s*\n", text):
        t = blk.strip()
        if not t:
            continue
        m = COMP_RE.match(t)
        if m and not t.startswith(("type ", "qualifier ")):
            out.append((m.group(2), t))
        else:
            out.append((None, t))
    return out


def bench_library(suite, b):
    """Components given to a benchmark.  A suite with CORE_LIB gives each
    benchmark the core library (as in the original per-benchmark specs) plus the
    components used by the intended solutions and the wrong candidates of its
    family; otherwise the whole shared library."""
    names = [n for n, _ in lib_blocks(suite) if n]
    core = getattr(suite, "CORE_LIB", None)
    if core is None:
        return names
    used = set(core)
    for c in suite.B:
        if c["family"] == b["family"]:
            for sx in [c["sol"]] + [n for _, n in c["negs"]]:
                used |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", sx))
    return [n for n in names if n in used]


def spec_text(suite, b, full=False):
    keep = None if full else set(bench_library(suite, b))
    parts = [t for n, t in lib_blocks(suite) if n is None or keep is None or n in keep]
    return "\n\n".join(parts) + "\n\n" + b["goal"].strip() + "\n"


def make_pool(suite, spec, Q, env_sorted, funcs=()):
    pool = Pool(suite.decompose, Q, spec.quals, funcs)
    for (s, v) in env_sorted:
        if s is not None:
            pool.add(s, v)
    return pool.close()


def ev_ok(suite, spec, Q, pred, env, sorts, funcs=()):
    pool = make_pool(suite, spec, Q, [(sorts.get(k), v) for k, v in env.items()], funcs)
    return ev_pred(pred, env, Q, pool)


def pick_function(suite, spec, ctx, Q, arrow, rnd, absparams=()):
    """Choose a concrete function for an arrow-typed parameter.
    Returns (callable, binding) where binding = (abstract name, interpretation) or None."""
    ret = arrow.ret
    pr = ret.pred
    if pr["k"] == "eq" and pr["a"]["k"] == "app" and pr["a"]["q"]["rel"] in absparams:
        name = pr["a"]["q"]["rel"]
        pool = suite.BOOL_FUNS if ret.sort == "bool" else suite.INT_FUNS
        h = rnd.choice(pool)
        return h, (name, lambda *a, h=h: h(*a[:-1]) == a[-1])
    cands = ctx.arrow_candidates()
    for h in cands:
        ok = True
        for x in range(-3, 7):
            env = {arrow.params[0][0]: x, ret.v: h(x)}
            if not ev_ok(suite, spec, Q, ret.pred, env, {arrow.params[0][0]: "int", ret.v: ret.sort}):
                ok = False
                break
        if ok:
            return h, None
    raise RuntimeError("no concrete function satisfies %s" % hegel.subst_pred)


def gen_args(suite, spec, ctx, Q, params, rnd, absparams=(), tries=3000):
    """Random arguments satisfying the refinements of params (rejection sampling)."""
    Q = dict(Q)
    for _ in range(tries):
        env, sorts, ok = {}, {}, True
        bindings = []
        for (x, a) in params:
            if isinstance(a, Arrow):
                h, bnd = pick_function(suite, spec, ctx, Q, a, rnd, absparams)
                if bnd:
                    Q[bnd[0]] = bnd[1]
                    bindings.append(bnd)
                env[x] = h
                continue
            val = suite.gen(a.sort, rnd, ctx)
            e2 = dict(env)
            e2[a.v] = val
            s2 = dict(sorts)
            s2[a.v] = a.sort
            if a.pred["k"] != "true" and not ev_ok(suite, spec, Q, a.pred, e2, s2):
                ok = False
                break
            env[x] = val
            sorts[x] = a.sort
        if ok:
            return env, sorts, Q
    return None


class Result:
    def __init__(self):
        self.lines = []
        self.fail = 0

    def ok(self, msg):
        self.lines.append("  ok    " + msg)

    def bad(self, msg):
        self.fail += 1
        self.lines.append("  FAIL  " + msg)
        print("  FAIL  " + msg)


def check_library(suite, spec, rnd, n, res):
    for name, ty in sorted(spec.lib.items()):
        if isinstance(ty, Base):
            for _ in range(5):
                ctx = suite.Ctx(rnd)
                Q = suite.quals(ctx)
                val = suite.impls(ctx)[name]
                if not ev_ok(suite, spec, Q, ty.pred, {ty.v: val}, {ty.v: ty.sort}):
                    res.bad("library %s: constant violates its spec" % name)
                    break
            continue
        passed, tried = 0, 0
        for _ in range(n):
            ctx = suite.Ctx(rnd)
            Q = suite.quals(ctx)
            g = gen_args(suite, spec, ctx, Q, ty.params, rnd, spec.absparams[name], tries=400)
            if g is None:
                continue
            env, sorts, Q2 = g
            tried += 1
            out = suite.impls(ctx)[name](*[env[x] for x, _ in ty.params])
            e2 = dict(env)
            e2[ty.ret.v] = out
            s2 = dict(sorts)
            s2[ty.ret.v] = ty.ret.sort
            funcs = [env[x] for x, a in ty.params if isinstance(a, Arrow)]
            e2 = {k: v for k, v in e2.items() if k in s2}
            if not ev_ok(suite, spec, Q2, ty.ret.pred, e2, s2, funcs):
                res.bad("library %s UNSOUND on %r -> %r" % (name, {k: env[k] for k in sorts}, out))
                break
            passed += 1
        else:
            if tried == 0:
                res.bad("library %s: could not generate arguments satisfying the precondition" % name)
            else:
                res.ok("library %s (%d tests)" % (name, passed))
        print("   lib %s done" % name, flush=True)


def run_case(suite, spec, sol, env, sorts, ctx, Q, goal):
    """Run a solution on one input; return (status, output) with status in
    'ok' | 'wrong' | 'pre' | 'error'."""
    impl = suite.impls(ctx)

    def dom_factory(e, s):
        return make_pool(suite, spec, Q, [(s.get(k), v) for k, v in e.items()])
    try:
        out = run_solution(sol, env, spec, impl, Q, dom_factory)
    except Precondition as ex:
        return "pre", str(ex)
    except Exception as ex:  # runtime failure of an ill-typed candidate
        return "error", repr(ex)
    e2 = {k: v for k, v in env.items() if k in sorts}
    e2[goal.ret.v] = out
    s2 = dict(sorts)
    s2[goal.ret.v] = goal.ret.sort
    return ("ok" if ev_ok(suite, spec, Q, goal.ret.pred, e2, s2) else "wrong"), out


def check_bench(suite, b, spec, rnd, n, res, siblings, use_z3):
    gname, goal, _ = spec.goals[0]
    sol = parse_sexpr(b["sol"])
    inputs = []
    for _ in range(n):
        ctx = suite.Ctx(rnd)
        Q = suite.quals(ctx)
        g = gen_args(suite, spec, ctx, Q, goal.params, rnd)
        if g is None:
            res.bad("%s: cannot generate inputs satisfying the goal precondition" % b["name"])
            return
        inputs.append((g[0], g[1], ctx, g[2]))
    good = True
    for env, sorts, ctx, Q in inputs:
        st, out = run_case(suite, spec, sol, env, sorts, ctx, Q, goal)
        if st != "ok":
            res.bad("%s: intended solution %s on %r -> %r" % (b["name"], st, {k: env[k] for k in sorts}, out))
            good = False
            break
    if good:
        res.ok("%s: intended solution satisfies the goal (%d tests)" % (b["name"], len(inputs)))
    negs = list(b["negs"]) + [("sibling " + s["name"], s["sol"]) for s in siblings]
    for label, src in negs:
        neg = parse_sexpr(src)
        verdict = None
        for env, sorts, ctx, Q in inputs:
            st, out = run_case(suite, spec, neg, env, sorts, ctx, Q, goal)
            if st != "ok":
                verdict = (st, {k: env[k] for k in sorts}, out)
                break
        sib = label[len("sibling "):] if label.startswith("sibling ") else None
        if verdict is None and sib in b.get("accept", {}):
            res.ok("%s: accepts [%s] -- expected: %s" % (b["name"], label, b["accept"][sib]))
        elif verdict is None:
            res.bad("%s: NOT PRECISE - accepts wrong candidate [%s] %s" % (b["name"], label, src))
        else:
            why = {"wrong": "violates goal", "pre": "violates a library precondition",
                   "error": "crashes"}[verdict[0]]
            res.ok("%s: rejects [%s] (%s)" % (b["name"], label, why))
    if use_z3:
        notes = []
        t0 = time.time()
        try:
            r = hegel.verify_solution(spec, sol, goal, lambda k, m: notes.append((k, m)))
        except hegel.SpecError as ex:
            res.bad("%s: VC generation error: %s" % (b["name"], ex))
            return
        bad = [m for k, m in notes if k != "ok"]
        if bad:
            for k, m in notes:
                if k != "ok":
                    res.bad("%s: z3 %s: %s" % (b["name"], "cannot prove" if k == "fail" else "unknown", m))
        else:
            res.ok("%s: intended solution type-checks against the library specs (%d VCs, %.1fs)"
                   % (b["name"], r["ok"], time.time() - t0))


PAPER = {  # file name -> name used in Fig. 21 / Fig. 22 of the technical report
    "nth1": "Nth1", "nth2": "Nth2", "nth3": "Nth3",
    "revAppend1": "RevApp1", "revAppend2": "RevApp2", "revAppend3": "RevApp3",
    "revZip1": "RevZip1", "revZip2": "RevZip2", "revZip3": "RevZip3",
    "splitAt1": "SplitAt", "splitAt2": "SplitAt2", "splitAt3": "SplitAt3",
    "nthIcr1": "Nth_Incr1", "nthIcr2": "Nth_Incr2", "nthIcr3": "Nth_Incr3",
    "containsEdge1": "CEdge1", "containsEdge2": "CEdge2", "containsEdge3": "CEdge3",
    "appendN1": "AppendN1", "appendN2": "AppendN2", "appendN3": "AppendN3",
    "splitStr1": "SplitStr1", "splitStr2": "SplitStr2", "splitStr3": "SplitStr3",
    "lookUpRange1": "LookRange1", "lookUpRange2": "LookRange2", "lookUpRange3": "LookRange3",
    "map1": "Map1", "map2": "Map2", "map3": "Map3",
    "mapDouble1": "MapDouble1", "mapDouble2": "MapDouble2", "mapDouble3": "MapDouble3",
    "applyNAdd1": "ApplyNAdd1", "applyNAdd2": "ApplyNAdd2", "applyNAdd3": "ApplyNAdd3",
    "applyNInv1": "ApplyNInv1", "applyNInv2": "ApplyNInv2", "applyNInv3": "ApplyNInv3",
    "applyList1": "ApplyList1", "applyList2": "ApplyList2", "applyList3": "ApplyList3",
    "NLInsert": "NLInsert", "NLRemove": "NLRemove", "NLRRemove": "NLR_Remove", "NLInv": "NLInv",
    "FWInsert": "FWInsert", "FWMkCentral": "FWMkCentral", "FWInsCons": "FWInsConn",
    "FWInvert": "FWInvert", "FWInvertDel": "FWInvertDel",
}


def write_index(suites):
    out = ["# Benchmark index", "",
           "Generated by `tools/check.py` from `tools/suite_*.py`; do not edit by hand.", "",
           "Solutions are in the A-normal-form notation used by the checker:",
           "`(let x (f a b) e)`, `(if c e1 e2)`; every one of them is verified (concretely and",
           "with z3) against the goal of its file. They are *one* intended solution, not the",
           "only one Hegel may return.", ""]
    for suite in suites:
        out += ["## %s" % suite.NAME, "",
                "| file | paper | description | original query | intended solution |",
                "|---|---|---|---|---|"]
        for b in suite.B:
            desc = b["desc"] + ((" *(" + b["note"] + ")*") if b["note"] else "")
            out.append("| [%s](%s/%s.spec) | %s | %s | `%s` | `%s` |" % (
                b["name"], suite.NAME, b["name"], PAPER.get(b["name"], ""), desc.replace("|", "\\|"),
                b["hplus"].replace("|", "\\|"), b["sol"]))
        out.append("")
    with open(os.path.join(ROOT, "BENCHMARKS.md"), "w") as fh:
        fh.write("\n".join(out) + "\n")


def signature(spec):
    g = spec.goals[0][1]
    return (tuple((x, a.sort if isinstance(a, Base) else "fun") for x, a in g.params), g.ret.sort)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", default="all")
    ap.add_argument("--only", default=None)
    ap.add_argument("--tests", type=int, default=60)
    ap.add_argument("--libtests", type=int, default=60)
    ap.add_argument("--no-z3", action="store_true")
    ap.add_argument("--no-lib", action="store_true")
    ap.add_argument("--no-write", action="store_true")
    ap.add_argument("--seed", type=int, default=7)
    args = ap.parse_args()
    if not os.path.exists(hegel.SPECJSON):
        sys.exit("tools/specjson missing: run tools/build_specjson.sh first")
    names = list(SUITES) if args.suite == "all" else [args.suite]
    report = ["# Check report", ""]
    total_fail = 0
    for sname in names:
        suite = importlib.import_module(SUITES[sname])
        Pool.NO_CLOSE = set(getattr(suite, "NO_CLOSE", ()))
        rnd = random.Random(args.seed)
        outdir = os.path.join(ROOT, suite.NAME)
        os.makedirs(outdir, exist_ok=True)
        res = Result()
        print("== suite %s (%d benchmarks)" % (suite.NAME, len(suite.B)))
        specs = {}
        for b in suite.B:
            path = os.path.join(outdir, b["name"] + ".spec")
            if not args.no_write:
                with open(path, "w") as fh:
                    fh.write(spec_text(suite, b))
            try:
                sp = hegel.Spec(path)
            except hegel.SpecError as ex:
                res.bad("%s: %s" % (b["name"], ex))
                continue
            errs = hegel.Linter(sp).run()
            for e in errs:
                res.bad("%s: lint: %s" % (b["name"], e))
            if not errs:
                res.ok("%s: parses with the artifact parser and lints clean" % b["name"])
                specs[b["name"]] = sp
        if not args.no_lib and specs:
            print("-- library soundness", flush=True)
            # the whole shared library (each benchmark gets a subset of it)
            full = os.path.join(TOOLS, "_build", "lib_full_%s.spec" % sname)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "w") as fh:
                fh.write(spec_text(suite, suite.B[0], full=True))
            check_library(suite, hegel.Spec(full), rnd, args.libtests, res)
        for b in suite.B:
            if args.only and b["name"] != args.only:
                continue
            if b["name"] not in specs:
                continue
            print("-- %s" % b["name"], flush=True)
            sib = [s for s in suite.B if s["family"] == b["family"] and s["name"] != b["name"]
                   and s["name"] in specs and signature(specs[s["name"]]) == signature(specs[b["name"]])]
            check_bench(suite, b, specs[b["name"]], rnd, args.tests, res, sib, not args.no_z3)
        report.append("## %s: %d problem(s)" % (suite.NAME, res.fail))
        report.append("")
        report.append("```")
        report.extend(res.lines)
        report.append("```")
        report.append("")
        total_fail += res.fail
        print("== %s: %d problem(s)" % (suite.NAME, res.fail))
    if not args.only and args.suite == "all":
        write_index([importlib.import_module(SUITES[s]) for s in names])
        with open(os.path.join(TOOLS, "REPORT.md"), "w") as fh:
            fh.write("\n".join(report) + "\n")
    sys.exit(1 if total_fail else 0)


if __name__ == "__main__":
    main()
