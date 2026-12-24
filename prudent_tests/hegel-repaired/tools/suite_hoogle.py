"""RQ1 suite (Fig. 21 of the paper / tech report): 14 Hoogle+/Hectare queries x 3
refinements = 42 benchmarks.  The components are specified once, in
tools/lib_hoogle.spec; each benchmark gets a subset of them (CORE_LIB below).

For every benchmark we record
  desc      the description from Fig. 21 of the LTA technical report
  hplus     the original (unrefined) Hoogle+ query type
  goal      the refined Hegel query (spec-language text)
  sol       an intended solution (A-normal form s-expression) -- checked to satisfy the
            goal concretely AND to type-check against the library specs (z3)
  negs      wrong candidates that the goal must reject (sibling-variant solutions are
            added automatically); this is how "precise" is checked
Qualifier meanings and reference implementations of all library components are
given below; they are used to test that every library spec is *sound*.
"""

import random

NAME = "Hoogle+"
LIB = "lib_hoogle.spec"
# Each benchmark gets this core library -- the counterparts of the 15 components
# of the original per-benchmark specs (prudent_tests/hegel/Hoogle+/*.spec: ep length
# rev compare_lengths cons hd tl nth append combine splitAt null last init take;
# compare_lengths has no counterpart) -- plus the components used by the intended
# solutions and wrong candidates of its family (see check.bench_library).
CORE_LIB = ["zero", "length", "rev", "cons", "hd", "tl", "index", "append", "zip",
            "splitAt", "null", "last", "init", "take"]
NO_CLOSE = {"fiter"}   # f^n(x) grows too fast to enumerate; goals bind it definitionally


# ----------------------------------------------------------------------------- values
class Fn:
    """A first-order function value (sort `fn`, used by ApplyList)."""

    def __init__(self, name, f):
        self.name, self.f = name, f

    def __call__(self, x):
        return self.f(x)

    def __repr__(self):
        return self.name


FN_POOL = [Fn("(+1)", lambda x: x + 1), Fn("(*2)", lambda x: 2 * x), Fn("(-3)", lambda x: x - 3),
           Fn("sq", lambda x: x * x), Fn("neg", lambda x: -x), Fn("(*3+1)", lambda x: 3 * x + 1),
           Fn("const7", lambda x: 7)]
INT_FUNS = [Fn("f+1", lambda x: x + 1), Fn("f*2", lambda x: 2 * x), Fn("f-3", lambda x: x - 3),
            Fn("fsq", lambda x: x * x), Fn("fneg", lambda x: -x), Fn("f*3+1", lambda x: 3 * x + 1),
            Fn("fmod3", lambda x: x % 3), Fn("fid", lambda x: x)]
BOOL_FUNS = [Fn("pos", lambda x: x > 0), Fn("even", lambda x: x % 2 == 0), Fn("lt3", lambda x: x < 3),
             Fn("odd", lambda x: x % 2 != 0)]


class Ctx:
    """Meaning of the query's function arguments: fapp, gapp, papp (and fiter)."""

    def __init__(self, rnd):
        self.f = rnd.choice(INT_FUNS)
        self.g = rnd.choice(INT_FUNS)
        self.pr = rnd.choice(BOOL_FUNS)

    def arrow_candidates(self):
        return [self.f, self.g, self.pr] + INT_FUNS + BOOL_FUNS


def _iter(f, n, x):
    for _ in range(max(n, 0)):
        x = f(x)
    return x


def quals(ctx):
    def nth(l, i):
        return l[i] if 0 <= i < len(l) else 0

    def first(pred, l, k, sel, default=0):
        for pr in l:
            if pred(pr, k):
                return sel(pr)
        return default
    return {
        "llen": len, "nth": nth, "lmem": lambda l, x: x in l,
        "ppr1": lambda e: e[0], "ppr2": lambda e: e[1], "plen": len,
        "pnth": lambda l, i: l[i] if 0 <= i < len(l) else (0, 0),
        "haskey": lambda l, k: any(a == k for a, _ in l),
        "hasval": lambda l, k: any(b == k for _, b in l),
        "valof": lambda l, k: first(lambda pr, k: pr[0] == k, l, k, lambda pr: pr[1]),
        "keyof": lambda l, k: first(lambda pr, k: pr[1] == k, l, k, lambda pr: pr[0]),
        "fst": lambda x: x[0], "snd": lambda x: x[1],
        "slen": len, "snth": lambda s, i: s[i] if 0 <= i < len(s) else "#",
        "smem": lambda s, c: c in s, "sidx": lambda s, c: s.index(c) if c in s else -1,
        "sfst": lambda x: x[0], "ssnd": lambda x: x[1],
        "fnlen": len, "fnth": lambda l, i: l[i] if 0 <= i < len(l) else FN_POOL[0],
        "apply": lambda h, x: h(x),
        "fapp": ctx.f, "gapp": ctx.g, "papp": ctx.pr,
        "fiter": lambda n, x: _iter(ctx.f, n, x),
    }


def impls(ctx):
    def need(c):
        if not c:
            raise ValueError("library precondition")
    return {
        "zero": 0, "inc": lambda x: x + 1, "dec": lambda x: x - 1,
        "plus": lambda x, y: x + y, "minus": lambda x, y: x - y, "eqi": lambda x, y: x == y,
        "notb": lambda a: not a, "andb": lambda a, b: a and b, "orb": lambda a, b: a or b,
        "nil": (), "length": len, "null": lambda l: len(l) == 0, "elem": lambda x, l: x in l,
        "singleton": lambda x: (x,), "cons": lambda x, l: (x,) + l, "snoc": lambda l, x: l + (x,),
        "append": lambda a, b: a + b, "rev": lambda l: tuple(reversed(l)),
        "hd": lambda l: l[0], "last": lambda l: l[-1], "tl": lambda l: l[1:], "init": lambda l: l[:-1],
        "index": lambda l, n: l[n], "take": lambda n, l: l[:n], "drop": lambda n, l: l[n:],
        "replicate": lambda n, x: (x,) * n,
        "splitAt": lambda n, l: (l[:n], l[n:]),
        "fst": lambda x: x[0], "snd": lambda x: x[1], "mkpair": lambda a, b: (a, b),
        "swap": lambda x: (x[1], x[0]),
        "map": lambda f, l: tuple(f(x) for x in l),
        "filter": lambda h, l: tuple(x for x in l if h(x)),
        "compose": lambda f, g, z: f(g(z)),
        "applyN": lambda f, n, x: _iter(f, n, x),
        "pfst": lambda e: e[0], "psnd": lambda e: e[1], "mkipair": lambda a, b: (a, b),
        "plength": len, "phd": lambda l: l[0], "plast": lambda l: l[-1],
        "zip": lambda a, b: tuple(zip(a, b)), "prev": lambda l: tuple(reversed(l)),
        "swapall": lambda l: tuple((b, a) for a, b in l),
        "hasKey": lambda k, l: any(a == k for a, _ in l),
        "lookup": lambda k, l: next(b for a, b in l if a == k),
        "slength": len, "selem": lambda c, s: c in s, "sindex": lambda s, c: s.index(c),
        "stake": lambda n, s: s[:n], "sdrop": lambda n, s: s[n:],
        "scons": lambda c, s: c + s, "ssnoc": lambda s, c: s + c, "sreverse": lambda s: s[::-1],
        "mkspair": lambda a, b: (a, b), "sswap": lambda x: (x[1], x[0]),
        "sfst": lambda x: x[0], "ssnd": lambda x: x[1],
        "fnlength": len, "fhead": lambda l: l[0], "flast": lambda l: l[-1],
        "fapply": lambda h, x: h(x), "ap": lambda fl, xs: tuple(h(x) for h in fl for x in xs),
    }


def decompose(sort, v):
    if sort == "ipair":
        return [("int", v[0]), ("int", v[1])]
    if sort == "plist":
        return [(("list", "int"), v[0]), (("list", "int"), v[1])]
    if sort == "spair":
        return [("string", v[0]), ("string", v[1])]
    if sort == "string":
        return [("char", c) for c in v]
    return []


def gen(sort, rnd, ctx):
    if sort == "int":
        return rnd.randint(-2, 6)
    if sort == "bool":
        return rnd.random() < 0.5
    if sort == "char":
        return rnd.choice("abcd")
    if sort == "string":
        return "".join(rnd.choice("abcd") for _ in range(rnd.randint(0, 6)))
    if sort == "ipair":
        return (rnd.randint(0, 4), rnd.randint(0, 4))
    if sort == "plist":
        return (gen(("list", "int"), rnd, ctx), gen(("list", "int"), rnd, ctx))
    if sort == "spair":
        return (gen("string", rnd, ctx), gen("string", rnd, ctx))
    if sort == "fn":
        return rnd.choice(FN_POOL)
    if isinstance(sort, tuple):
        return tuple(gen(sort[1], rnd, ctx) for _ in range(rnd.randint(0, 6)))
    raise ValueError(sort)


# ----------------------------------------------------------------------------- goals
IDX = r"llen (z) > i /\ not (0 > i)"   # documentation only

F_ARG = r"(f : (x : int) -> {v : int | v == fapp (x)})"
G_ARG = r"(g : (x : int) -> {v : int | v == gapp (x)})"
P_ARG = r"(pr : (x : int) -> {v : bool | [v = true] <=> papp (x) = true})"

NTH_PRE = r"(x : int) -> (y : int) -> (z : {v : [int] | llen (v) > x /\ llen (v) > y /\ not (0 > x) /\ not (0 > y)}) ->"
SPLIT_PRE = r"(x : {v : int | not (0 > v)}) -> (y : {v : int | not (0 > v)}) ->"
STR_PRE = r"(s : string) -> (c : {v : char | smem (s, v) = true}) ->"
F_FAMILY = {}

B = []


def bench(name, family, desc, hplus, goal, sol, negs=(), note="", accept=None):
    """accept: {sibling name: reason} for sibling solutions that are *legitimately*
    also solutions of this goal (reported, not counted as imprecision)."""
    B.append(dict(name=name, family=family, desc=desc, hplus=hplus, goal=goal, sol=sol,
                  negs=list(negs), note=note, accept=accept or {}))


# --- Nth ---------------------------------------------------------------------
H = "Int -> Int -> [a] -> [a]"
bench("nth1", "Nth", "Swap i and j indexes in l: l ++ [l!!i, l!!j] (Hoogle+ examples E1)", H,
      r"""goal : """ + NTH_PRE + r"""
    {v : [int] | llen (v) == llen (z) + 2 /\
        (\(i : int). (llen (z) > i /\ not (0 > i)) => nth (v, i) == nth (z, i)) /\
        (\(k : int). k == llen (z) => nth (v, k) == nth (z, x)) /\
        (\(k : int). k == llen (z) + 1 => nth (v, k) == nth (z, y))};""",
      "(let a (index z x) (let b (index z y) (let z1 (snoc z a) (snoc z1 b))))",
      [("hoogle+ (types only)", "(let d (drop y z) (drop x d))"),
       ("elements swapped", "(let a (index z x) (let b (index z y) (let z1 (snoc z b) (snoc z1 a))))"),
       ("reversed prefix", "(let a (index z x) (let b (index z y) (let r (rev z) (let z1 (snoc r a) (snoc z1 b)))))")])
bench("nth2", "Nth", "Swap i and j in reverse l: [l!!j, l!!i] ++ reverse l  (= reverse (l ++ [l!!i, l!!j]))", H,
      r"""goal : """ + NTH_PRE + r"""
    {v : [int] | llen (v) == llen (z) + 2 /\
        (\(k : int). k == 0 => nth (v, k) == nth (z, y)) /\
        (\(k : int). k == 1 => nth (v, k) == nth (z, x)) /\
        (\(i : int), (j : int), (k : int). (llen (z) > i /\ not (0 > i) /\ i + j + 1 == llen (z) /\ k == i + 2) => nth (v, k) == nth (z, j))};""",
      "(let a (index z x) (let b (index z y) (let r (rev z) (let r1 (cons a r) (cons b r1)))))",
      [("hoogle+ (types only)", "(let d (drop y z) (drop x d))"),
       ("no reverse", "(let a (index z x) (let b (index z y) (let r1 (cons a z) (cons b r1))))")])
bench("nth3", "Nth", "Increment values at i and j, and swap: l ++ [l!!j + 1, l!!i + 1]", H,
      r"""goal : """ + NTH_PRE + r"""
    {v : [int] | llen (v) == llen (z) + 2 /\
        (\(i : int). (llen (z) > i /\ not (0 > i)) => nth (v, i) == nth (z, i)) /\
        (\(k : int). k == llen (z) => nth (v, k) == nth (z, y) + 1) /\
        (\(k : int). k == llen (z) + 1 => nth (v, k) == nth (z, x) + 1)};""",
      "(let a (index z x) (let b (index z y) (let a1 (inc a) (let b1 (inc b) (let z1 (snoc z b1) (snoc z1 a1))))))",
      [("not incremented", "(let a (index z x) (let b (index z y) (let z1 (snoc z b) (snoc z1 a))))"),
       ("not swapped", "(let a (index z x) (let b (index z y) (let a1 (inc a) (let b1 (inc b) (let z1 (snoc z a1) (snoc z1 b1))))))")])

# --- RevAppend ----------------------------------------------------------------
H = "[a] -> [a]"
bench("revAppend1", "RevApp", "Reverse l and append it to l: l ++ reverse l (Hoogle+ examples E2)", H,
      r"""goal : (z : [int]) ->
    {v : [int] | llen (v) == llen (z) + llen (z) /\
        (\(i : int). (llen (z) > i /\ not (0 > i)) => nth (v, i) == nth (z, i)) /\
        (\(i : int), (j : int), (k : int). (llen (z) > i /\ not (0 > i) /\ i + j + 1 == llen (z) /\ k == i + llen (z)) => nth (v, k) == nth (z, j))};""",
      "(let r (rev z) (append z r))",
      [("hoogle+ (types only)", "(rev z)"), ("identity", "z"), ("l ++ l", "(append z z)")])
bench("revAppend2", "RevApp", "Append l to itself and reverse: reverse (l ++ l)", H,
      r"""goal : (z : [int]) ->
    {v : [int] | llen (v) == llen (z) + llen (z) /\
        (\(i : int), (j : int). (llen (z) > i /\ not (0 > i) /\ i + j + 1 == llen (z)) => nth (v, i) == nth (z, j)) /\
        (\(i : int), (j : int), (k : int). (llen (z) > i /\ not (0 > i) /\ i + j + 1 == llen (z) /\ k == i + llen (z)) => nth (v, k) == nth (z, j))};""",
      "(let a (append z z) (rev a))",
      [("hoogle+ (types only)", "(rev z)"), ("l ++ l", "(append z z)")])
bench("revAppend3", "RevApp", "Reverse l, append l, and reverse: reverse (reverse l ++ l) = reverse l ++ l", H,
      r"""goal : (z : [int]) ->
    {v : [int] | llen (v) == llen (z) + llen (z) /\
        (\(i : int), (j : int). (llen (z) > i /\ not (0 > i) /\ i + j + 1 == llen (z)) => nth (v, i) == nth (z, j)) /\
        (\(i : int), (k : int). (llen (z) > i /\ not (0 > i) /\ k == i + llen (z)) => nth (v, k) == nth (z, i))};""",
      "(let r (rev z) (let a (append r z) (rev a)))",
      [("hoogle+ (types only)", "(rev z)"), ("l ++ l", "(append z z)")])

# --- RevZip -------------------------------------------------------------------
H = "[a] -> [b] -> [(a, b)]"
ZIP_PRE = r"(x : [int]) -> (y : {v : [int] | llen (v) == llen (x)}) ->"
bench("revZip1", "RevZip", "Reverse the first list and zip it with the second: zip (reverse x) y", H,
      r"""goal : """ + ZIP_PRE + r"""
    {v : [ipair] | plen (v) == llen (x) /\
        (\(i : int), (j : int), (e : ipair). (llen (x) > i /\ not (0 > i) /\ i + j + 1 == llen (x) /\ e = pnth (v, i)) =>
            (ppr1 (e) == nth (x, j) /\ ppr2 (e) == nth (y, i)))};""",
      "(let r (rev x) (zip r y))",
      [("hoogle+ (types only)", "(zip x y)")])
bench("revZip2", "RevZip", "Reverse the second list and zip the first with it: zip x (reverse y) (Hoogle+ examples E3)", H,
      r"""goal : """ + ZIP_PRE + r"""
    {v : [ipair] | plen (v) == llen (x) /\
        (\(i : int), (j : int), (e : ipair). (llen (x) > i /\ not (0 > i) /\ i + j + 1 == llen (x) /\ e = pnth (v, i)) =>
            (ppr1 (e) == nth (x, i) /\ ppr2 (e) == nth (y, j)))};""",
      "(let r (rev y) (zip x r))",
      [("hoogle+ (types only)", "(zip x y)")])
bench("revZip3", "RevZip", "Zip the two lists and reverse: reverse (zip x y)", H,
      r"""goal : """ + ZIP_PRE + r"""
    {v : [ipair] | plen (v) == llen (x) /\
        (\(i : int), (j : int), (e : ipair). (llen (x) > i /\ not (0 > i) /\ i + j + 1 == llen (x) /\ e = pnth (v, i)) =>
            (ppr1 (e) == nth (x, j) /\ ppr2 (e) == nth (y, j)))};""",
      "(let w (zip x y) (prev w))",
      [("hoogle+ (types only)", "(zip x y)")])

# --- SplitAt (the paper's motivating example, Fig. 1) ---------------------------
H = "Int -> Int -> [a] -> ([a], [a])"
bench("splitAt1", "SplitAt", "Split l at x, keep y-drop in the second projection: (take x l, drop y l) (Fig. 1; Hoogle+ examples E5)", H,
      r"""goal : """ + SPLIT_PRE + r""" (z : {v : [int] | not (x > y) /\ not (y > llen (v))}) ->
    {v : plist | \(a : [int]), (b : [int]). (fst (v) = a /\ snd (v) = b) =>
        (llen (a) == x /\
         (\(i : int). (llen (a) > i /\ not (0 > i)) => nth (a, i) == nth (z, i)) /\
         llen (b) + y == llen (z) /\
         (\(i : int), (j : int). (llen (b) > i /\ not (0 > i) /\ j == i + y) => nth (b, i) == nth (z, j)))};""",
      "(let s (splitAt y z) (let a (fst s) (let t (take x a) (let b (snd s) (mkpair t b)))))",
      [("hoogle+ / Fig.1 (types only)", "(let d (drop x z) (splitAt y d))"),
       ("Fig.1 (types only)", "(let t (take y z) (splitAt x t))"),
       ("plain splitAt", "(splitAt x z)")])
bench("splitAt2", "SplitAt", "Split l at x and drop y elements from the first projection: (drop y (take x l), drop x l)", H,
      r"""goal : """ + SPLIT_PRE + r""" (z : {v : [int] | not (y > x) /\ not (x > llen (v))}) ->
    {v : plist | \(a : [int]), (b : [int]). (fst (v) = a /\ snd (v) = b) =>
        (llen (a) + y == x /\
         (\(i : int), (j : int). (llen (a) > i /\ not (0 > i) /\ j == i + y) => nth (a, i) == nth (z, j)) /\
         llen (b) + x == llen (z) /\
         (\(i : int), (j : int). (llen (b) > i /\ not (0 > i) /\ j == i + x) => nth (b, i) == nth (z, j)))};""",
      "(let s (splitAt x z) (let a (fst s) (let d (drop y a) (let b (snd s) (mkpair d b)))))",
      [("plain splitAt", "(splitAt x z)")])
bench("splitAt3", "SplitAt", "Split l at x and drop (x - y) elements from the second projection: (take x l, drop (x-y) (drop x l))", H,
      r"""goal : """ + SPLIT_PRE + r""" (z : {v : [int] | not (y > x) /\ not (x + x > llen (v) + y)}) ->
    {v : plist | \(a : [int]), (b : [int]). (fst (v) = a /\ snd (v) = b) =>
        (llen (a) == x /\
         (\(i : int). (llen (a) > i /\ not (0 > i)) => nth (a, i) == nth (z, i)) /\
         llen (b) + x + x == llen (z) + y /\
         (\(i : int), (j : int). (llen (b) > i /\ not (0 > i) /\ j + y == i + x + x) => nth (b, i) == nth (z, j)))};""",
      "(let s (splitAt x z) (let a (fst s) (let b (snd s) (let k (minus x y) (let d (drop k b) (mkpair a d))))))",
      [("plain splitAt", "(splitAt x z)")])

# --- NthIncr -------------------------------------------------------------------
H = "Int -> [a] -> a"
bench("nthIcr1", "NthIncr", "Return the (n+1)-th element of l", H,
      r"""goal : (x : int) -> (xs : {v : [int] | llen (v) > x + 1 /\ not (0 > x)}) ->
    {v : int | \(k : int). k == x + 1 => v == nth (xs, k)};""",
      "(let k (inc x) (index xs k))",
      [("hoogle+ (types only)", "(index xs x)"), ("head", "(hd xs)")])
bench("nthIcr2", "NthIncr", "Return the (n-1)-th element of l", H,
      r"""goal : (x : int) -> (xs : {v : [int] | llen (v) + 1 > x /\ x > 0}) ->
    {v : int | \(k : int). k + 1 == x => v == nth (xs, k)};""",
      "(let k (dec x) (index xs k))",
      [("hoogle+ (types only)", "(index xs x)"), ("head", "(hd xs)")])
bench("nthIcr3", "NthIncr", "Return the n-th element of l, incremented (Hoogle+ examples E6)", H,
      r"""goal : (x : int) -> (xs : {v : [int] | llen (v) > x /\ not (0 > x)}) ->
    {v : int | v == nth (xs, x) + 1};""",
      "(let a (index xs x) (inc a))",
      [("hoogle+ (types only)", "(index xs x)")])

# --- ContainsEdge -----------------------------------------------------------------
H = "[Int] -> (Int, Int) -> Bool"
CE = r"""goal : (l : [int]) -> (e : ipair) ->
    {v : bool | \(a : int), (b : int). (a == ppr1 (e) /\ b == ppr2 (e)) => ([v = true] <=> %s)};"""
bench("containsEdge1", "CEdge", "True iff both the source and the target of the edge are in l", H,
      CE % r"(lmem (l, a) = true /\ lmem (l, b) = true)",
      "(let a (pfst e) (let b (psnd e) (let c1 (elem a l) (let c2 (elem b l) (andb c1 c2)))))",
      [("source only", "(let a (pfst e) (elem a l))")])
bench("containsEdge2", "CEdge", "True iff the source or the target of the edge is in l", H,
      CE % r"(lmem (l, a) = true \/ lmem (l, b) = true)",
      "(let a (pfst e) (let b (psnd e) (let c1 (elem a l) (let c2 (elem b l) (orb c1 c2)))))",
      [("source only", "(let a (pfst e) (elem a l))")])
bench("containsEdge3", "CEdge", "True iff the source is in l but the target is not", H,
      CE % r"(lmem (l, a) = true /\ lmem (l, b) = false)",
      "(let a (pfst e) (let b (psnd e) (let c1 (elem a l) (let c2 (elem b l) (let n2 (notb c2) (andb c1 n2))))))",
      [("source only", "(let a (pfst e) (elem a l))")])

# --- AppendN --------------------------------------------------------------------
H = "Int -> [a] -> [a]"
APN_PRE = r"(n : {v : int | not (0 > v)}) -> (l : {v : [int] | not (n > llen (v))}) ->"
bench("appendN1", "AppendN", "Append the first n elements of l to l: l ++ take n l", H,
      r"""goal : """ + APN_PRE + r"""
    {v : [int] | llen (v) == llen (l) + n /\
        (\(i : int). (llen (l) > i /\ not (0 > i)) => nth (v, i) == nth (l, i)) /\
        (\(i : int), (k : int). (n > i /\ not (0 > i) /\ k == i + llen (l)) => nth (v, k) == nth (l, i))};""",
      "(let t (take n l) (append l t))",
      [("hoogle+ (types only)", "(append l l)"), ("drop", "(drop n l)")])
bench("appendN2", "AppendN", "Append the first (n-1) elements of l to l: l ++ take (n-1) l", H,
      r"""goal : (n : {v : int | v > 0}) -> (l : {v : [int] | not (n > llen (v))}) ->
    {v : [int] | llen (v) + 1 == llen (l) + n /\
        (\(i : int). (llen (l) > i /\ not (0 > i)) => nth (v, i) == nth (l, i)) /\
        (\(i : int), (k : int). (n > i + 1 /\ not (0 > i) /\ k == i + llen (l)) => nth (v, k) == nth (l, i))};""",
      "(let m (dec n) (let t (take m l) (append l t)))",
      [("hoogle+ (types only)", "(append l l)")])
bench("appendN3", "AppendN", "Append the last n elements of l to l: l ++ drop (length l - n) l", H,
      r"""goal : """ + APN_PRE + r"""
    {v : [int] | llen (v) == llen (l) + n /\
        (\(i : int). (llen (l) > i /\ not (0 > i)) => nth (v, i) == nth (l, i)) /\
        (\(i : int), (j : int), (k : int). (n > i /\ not (0 > i) /\ j + n == i + llen (l) /\ k == i + llen (l)) => nth (v, k) == nth (l, j))};""",
      "(let len (length l) (let m (minus len n) (let t (drop m l) (append l t))))",
      [("hoogle+ (types only)", "(append l l)")])

# --- SplitStr --------------------------------------------------------------------
H = "String -> Char -> (String, String)"
STR_POST = r"""
    {v : spair | \(a : string), (b : string), (k : int). (%s) =>
        (slen (a) == k /\ slen (a) + slen (b) == slen (s) /\
         (\(i : int). (slen (a) > i /\ not (0 > i)) => snth (a, i) = snth (s, i)) /\
         (\(i : int), (j : int). (slen (b) > i /\ not (0 > i) /\ j == i + k) => snth (b, i) = snth (s, j)))};"""
bench("splitStr1", "SplitStr", "Split s just after the first occurrence of c (c stays in the first projection; Hoogle+ examples)", H,
      r"goal : " + STR_PRE + STR_POST % r"sfst (v) = a /\ ssnd (v) = b /\ k == sidx (s, c) + 1",
      "(let i (sindex s c) (let k (inc i) (let a (stake k s) (let b (sdrop k s) (mkspair a b)))))",
      [("hoogle+ (types only)", "(mkspair s s)")])
bench("splitStr2", "SplitStr", "Split s just after the first occurrence of c, and swap the pair", H,
      r"goal : " + STR_PRE + STR_POST % r"ssnd (v) = a /\ sfst (v) = b /\ k == sidx (s, c) + 1",
      "(let i (sindex s c) (let k (inc i) (let a (stake k s) (let b (sdrop k s) (mkspair b a)))))",
      [("hoogle+ (types only)", "(mkspair s s)")])
bench("splitStr3", "SplitStr", "Split s at the first occurrence of c, putting c in the second projection", H,
      r"goal : " + STR_PRE + STR_POST % r"sfst (v) = a /\ ssnd (v) = b /\ k == sidx (s, c)",
      "(let i (sindex s c) (let a (stake i s) (let b (sdrop i s) (mkspair a b))))",
      [("hoogle+ (types only)", "(mkspair s s)")])

# --- LookUpRange -------------------------------------------------------------------
H = "Eq a => [(a, b)] -> b -> a   (lookup k among the values, return its key)"
bench("lookUpRange1", "LookRange", "Look up k among the values of l and return its key (Hoogle+ failing examples)", H,
      r"""goal : (l : [ipair]) -> (k : {v : int | hasval (l, v) = true}) ->
    {v : int | v == keyof (l, k)};""",
      "(let s (swapall l) (lookup k s))",
      [("lookup by key", "(lookup k l)")],
      accept={"lookUpRange2": "k is required to be a value of l, so the fallback branch is dead",
              "lookUpRange3": "k is required to be a value of l, so the fallback branch is dead"})
bench("lookUpRange2", "LookRange", "Look up k among the values; if absent return the key of the last pair", H,
      r"""goal : (l : {v : [ipair] | plen (v) > 0}) -> (k : int) ->
    {v : int | (hasval (l, k) = true => v == keyof (l, k)) /\
               (hasval (l, k) = false => (\(i : int), (e : ipair). (i + 1 == plen (l) /\ e = pnth (l, i)) => v == ppr1 (e)))};""",
      "(let s (swapall l) (let b (hasKey k s) (if b (lookup k s) (let e (plast l) (pfst e)))))",
      [("lookup by key with default", "(let b (hasKey k l) (if b (lookup k l) (let e (plast l) (pfst e))))")])
bench("lookUpRange3", "LookRange", "Look up k among the values; if absent return the key of the first pair", H,
      r"""goal : (l : {v : [ipair] | plen (v) > 0}) -> (k : int) ->
    {v : int | (hasval (l, k) = true => v == keyof (l, k)) /\
               (hasval (l, k) = false => (\(i : int), (e : ipair). (i == 0 /\ e = pnth (l, i)) => v == ppr1 (e)))};""",
      "(let s (swapall l) (let b (hasKey k s) (if b (lookup k s) (let e (phd l) (pfst e)))))",
      [("lookup by key with default", "(let b (hasKey k l) (if b (lookup k l) (let e (phd l) (pfst e))))")])

# --- Map ---------------------------------------------------------------------------
H = "(a -> b) -> [a] -> [b]"
MAP_POST = r"""
    {v : [int] | llen (v) == llen (l) /\
        (\(i : int), (j : int), (a : int), (b : int). (llen (l) > i /\ not (0 > i) /\ %s /\ a == nth (l, j) /\ b == nth (v, i)) => %s)};"""
bench("map1", "Map", "Map f on l and increment each element", H,
      r"goal : " + F_ARG + r" -> (l : [int]) ->" + MAP_POST % ("j == i", "b == fapp (a) + 1"),
      "(let m (map f l) (map inc m))",
      [("hoogle+ (types only)", "(map f l)"), ("increment first", "(let m (map inc l) (map f m))")])
bench("map2", "Map", "Map f on l and decrement each element", H,
      r"goal : " + F_ARG + r" -> (l : [int]) ->" + MAP_POST % ("j == i", "b + 1 == fapp (a)"),
      "(let m (map f l) (map dec m))",
      [("hoogle+ (types only)", "(map f l)")])
bench("map3", "Map", "Map f on l, increment each element, and reverse (cf. Hoogle+ example E2)", H,
      r"goal : " + F_ARG + r" -> (l : [int]) ->" + MAP_POST % ("i + j + 1 == llen (l)", "b == fapp (a) + 1"),
      "(let m (map f l) (let m2 (map inc m) (rev m2)))",
      [("hoogle+ (types only)", "(map f l)")])

# --- MapDouble ------------------------------------------------------------------------
H = "(a -> b) -> (b -> a) -> [a] -> [a]"
MD = r"""goal : """ + F_ARG + r" -> " + G_ARG + r""" -> (l : [int]) ->
    {v : [int] | llen (v) == llen (l) /\
        (\(i : int), (a : int), (b : int). (llen (l) > i /\ not (0 > i) /\ a == nth (l, i) /\ b == nth (v, i)) => %s)};"""
bench("mapDouble1", "MapDouble", "Map f, followed by map g: map g (map f l)  (cf. Hoogle+ example E4)", H,
      MD % r"(\(c : int). c == fapp (a) => b == gapp (c))",
      "(let m (map f l) (map g m))",
      [("hoogle+ (types only)", "(map f l)")])
bench("mapDouble2", "MapDouble", "Map g, followed by map f: map f (map g l)", H,
      MD % r"(\(c : int). c == gapp (a) => b == fapp (c))",
      "(let m (map g l) (map f m))",
      [("hoogle+ (types only)", "(map f l)")],
      accept={"mapDouble3": "map (f . g) = map f . map g (extensionally equal)"})
bench("mapDouble3", "MapDouble", "Create the composition (f . g) and map it on l: map (f . g) l", H,
      MD % r"(exists (c : int). c == gapp (a) /\ b == fapp (c))",
      "(let h (compose f g) (map h l))",
      [("hoogle+ (types only)", "(map f l)")],
      note="extensionally equal to mapDouble2 (map (f . g) == map f . map g); see README",
      accept={"mapDouble2": "map (f . g) = map f . map g (extensionally equal)"})

# --- ApplyNAdd ------------------------------------------------------------------------
H = "(Int -> Int) -> Int -> Int -> Int"
ANA = r"""goal : """ + F_ARG + r""" -> (n : {v : int | not (0 > v)}) -> (m : int) ->
    {v : int | %s};"""
bench("applyNAdd1", "ApplyNAdd", "Apply f on m, n times, and add m: f^n(m) + m", H,
      ANA % r"\(w : int). w == fiter (n, m) => v == w + m",
      "(let w (applyN f n m) (plus w m))",
      [("hoogle+ (types only)", "(applyN f n m)")])
bench("applyNAdd2", "ApplyNAdd", "Apply f on m, n+1 times, and add m: f^(n+1)(m) + m", H,
      ANA % r"\(k : int), (w : int). (k == n + 1 /\ w == fiter (k, m)) => v == w + m",
      "(let k (inc n) (let w (applyN f k m) (plus w m)))",
      [("hoogle+ (types only)", "(applyN f n m)")])
bench("applyNAdd3", "ApplyNAdd", "Apply f on m, n+1 times, and add m+1: f^(n+1)(m) + m + 1", H,
      ANA % r"\(k : int), (w : int). (k == n + 1 /\ w == fiter (k, m)) => v == w + m + 1",
      "(let k (inc n) (let w (applyN f k m) (let s (plus w m) (inc s))))",
      [("hoogle+ (types only)", "(applyN f n m)")])

# --- ApplyNInv --------------------------------------------------------------------------
H = "(a -> Bool) -> (a -> b) -> (b -> a) -> [a] -> [a]"
ANI = r"""goal : """ + P_ARG + r" -> " + F_ARG + r" -> " + G_ARG + r""" -> (xs : [int]) ->
    {v : [int] | not (llen (v) > llen (xs)) /\
        (\(u : int). lmem (v, u) = true <=> (%s))};"""
bench("applyNInv1", "ApplyNInv", "Apply f then g on every element of l, and filter the result with p", H,
      ANI % r"papp (u) = true /\ (exists (w : int), (y : int). lmem (xs, w) = true /\ y == fapp (w) /\ u == gapp (y))",
      "(let m1 (map f xs) (let m2 (map g m1) (filter pr m2)))",
      [("hoogle+ (types only)", "(filter pr xs)")],
      note="membership-precise (set semantics) plus a length bound; see README")
bench("applyNInv2", "ApplyNInv", "Filter l with p, then apply f and g on every element", H,
      ANI % r"exists (w : int), (y : int). lmem (xs, w) = true /\ papp (w) = true /\ y == fapp (w) /\ u == gapp (y)",
      "(let l1 (filter pr xs) (let m1 (map f l1) (map g m1)))",
      [("hoogle+ (types only)", "(filter pr xs)")],
      note="membership-precise (set semantics) plus a length bound; see README")
bench("applyNInv3", "ApplyNInv", "Apply f and g on l, filter with p, then apply f and g again", H,
      ANI % r"exists (w : int), (y : int), (t : int), (s : int). lmem (xs, w) = true /\ y == fapp (w) /\ t == gapp (y) /\ papp (t) = true /\ s == fapp (t) /\ u == gapp (s)",
      "(let m1 (map f xs) (let m2 (map g m1) (let l1 (filter pr m2) (let m3 (map f l1) (map g m3)))))",
      [("hoogle+ (types only)", "(filter pr xs)")],
      note="membership-precise (set semantics) plus a length bound; see README")

# --- ApplyList ----------------------------------------------------------------------------
H = "[(a -> b)] -> a -> [b]"
bench("applyList1", "ApplyList", "Apply the head of the function list fl on s (Hoogle+ failing example)", H,
      r"""goal : (fl : {v : [fn] | fnlen (v) > 0}) -> (s : int) ->
    {v : [int] | llen (v) == 1 /\
        (\(i : int), (h : fn). (i == 0 /\ h = fnth (fl, i)) => nth (v, i) == apply (h, s))};""",
      "(let h (fhead fl) (let y (fapply h s) (singleton y)))",
      [("hoogle+ (types only)", "(let xs (singleton s) (ap fl xs))")])
bench("applyList2", "ApplyList", "Apply the last element of the function list fl on s", H,
      r"""goal : (fl : {v : [fn] | fnlen (v) > 0}) -> (s : int) ->
    {v : [int] | llen (v) == 1 /\
        (\(i : int), (j : int), (h : fn). (i + 1 == fnlen (fl) /\ j == 0 /\ h = fnth (fl, i)) => nth (v, j) == apply (h, s))};""",
      "(let h (flast fl) (let y (fapply h s) (singleton y)))",
      [("hoogle+ (types only)", "(let xs (singleton s) (ap fl xs))")])
bench("applyList3", "ApplyList", "Apply every f in fl on s, in sequence: fl <*> [s] (Hoogle+ successful example)", H,
      r"""goal : (fl : [fn]) -> (s : int) ->
    {v : [int] | llen (v) == fnlen (fl) /\
        (\(i : int), (h : fn). (fnlen (fl) > i /\ not (0 > i) /\ h = fnth (fl, i)) => nth (v, i) == apply (h, s))};""",
      "(let xs (singleton s) (ap fl xs))",
      [("singleton of head", "(let h (fhead fl) (let y (fapply h s) (singleton y)))")])
