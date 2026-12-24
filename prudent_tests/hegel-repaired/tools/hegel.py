"""Core of the hegel-repaired benchmark checker.

The .spec files are parsed by the artifact's own parser (tools/specjson, built from
specparser/*.ml); this module consumes the resulting JSON AST and provides

  * a well-sortedness linter for specifications (declared qualifiers, arities,
    argument/result sorts, bound variables, unsupported constructs);
  * a concrete evaluator for refinement predicates (bounded quantifiers), used to
    test library specs against reference implementations and goals against
    intended / wrong solutions;
  * an interpreter for solutions written in a tiny A-normal-form language;
  * a VC generator that type-checks a solution against the library and the goal,
    emitting SMT-LIB queries solved by the z3 binary.

Sorts are 'int' | 'bool' | 'string' | 'char' | '<named type>' | ('list', sort).
Predicates/expressions are kept in the JSON shape produced by specjson.
"""

import itertools
import json
import os
import re
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SPECJSON = os.path.join(HERE, "specjson")
BUILTIN = {"int", "bool", "string", "char", "unit"}


class SpecError(Exception):
    pass


# --------------------------------------------------------------------------- parse
def parse_spec_file(path):
    r = subprocess.run([SPECJSON, path], capture_output=True, text=True)
    out = r.stdout.strip()
    try:
        d = json.loads(out)
    except Exception:
        raise SpecError("specjson produced no JSON for %s: %s %s" % (path, out, r.stderr))
    if "error" in d:
        raise SpecError("parse error in %s at line %s near %r: %s"
                        % (path, d["line"], d["near"], d["error"]))
    return d


def sort_of_tyd(t):
    k = t["k"]
    if k in ("int", "bool", "string", "char", "unit"):
        return k
    if k == "named":
        return t["n"]
    if k == "list":
        return ("list", sort_of_tyd(t["e"]))
    raise SpecError("unsupported type constructor in spec: %s" % k)


def sort_str(s):
    return "[%s]" % sort_str(s[1]) if isinstance(s, tuple) else s


# Refinement types --------------------------------------------------------------
class Base:
    def __init__(self, v, sort, pred):
        self.v, self.sort, self.pred = v, sort, pred


class Arrow:
    def __init__(self, params, ret):
        self.params, self.ret = params, ret  # params: list of (name, Base|Arrow)


def conv_refty(j):
    k = j["k"]
    if k == "base":
        return Base(j["v"], sort_of_tyd(j["t"]), j["p"])
    if k == "arrow":
        a = conv_refty(j["a"])
        r = conv_refty(j["r"])
        if isinstance(r, Arrow):
            return Arrow([(j["x"], a)] + r.params, r.ret)
        return Arrow([(j["x"], a)], r)
    raise SpecError("unsupported refinement type form: %s" % k)


class Spec:
    """A parsed spec file: types, qualifiers (name -> shape sorts), library, goals."""

    def __init__(self, path):
        self.path = path
        d = parse_spec_file(path)
        self.json = d
        self.types = [t["name"] for t in d["typedefs"]]
        self.quals = {}
        for q in d["quals"]:
            if q["name"] in self.quals:
                raise SpecError("qualifier %s declared twice" % q["name"])
            self.quals[q["name"]] = [sort_of_tyd(s) for s in q["shape"]]
        self.lib = {}
        self.absparams = {}
        self.goals = []
        for s in d["specs"]:
            ty = conv_refty(s["ty"])
            if s["name"].startswith("goal"):
                self.goals.append((s["name"], ty, s["params"]))
            else:
                if s["name"] in self.lib:
                    raise SpecError("component %s declared twice" % s["name"])
                self.lib[s["name"]] = ty
                self.absparams[s["name"]] = s["params"]
        for n in ("nformulas", "nreldecs", "nprimdecs"):
            if d[n]:
                raise SpecError("%s: formulas/relations/primitive relations are not used by Hegel specs" % path)


# --------------------------------------------------------------------------- lint
class Linter:
    def __init__(self, spec):
        self.spec = spec
        self.errors = []

    def err(self, where, msg):
        self.errors.append("%s: %s" % (where, msg))

    def check_sort(self, where, s):
        if isinstance(s, tuple):
            return self.check_sort(where, s[1])
        if s not in BUILTIN and s not in self.spec.types:
            self.err(where, "undeclared type %s" % s)

    def run(self):
        sp = self.spec
        for q, shape in sp.quals.items():
            if len(shape) < 2:
                self.err("qualifier " + q, "needs at least one argument")
            for s in shape:
                self.check_sort("qualifier " + q, s)
        for name, ty in sp.lib.items():
            for p in sp.absparams[name]:
                if p not in sp.quals:
                    self.err(name, "abstract refinement %s must also be declared as a qualifier" % p)
            self.check_ty(name, ty, {})
        if len(sp.goals) != 1:
            self.err(sp.path, "expected exactly one goal, found %d" % len(sp.goals))
        for (gname, ty, params) in sp.goals:
            if not isinstance(ty, Arrow):
                self.err(gname, "goal must be a function type")
            self.check_ty(gname, ty, {})
        return self.errors

    def check_ty(self, where, ty, env):
        if isinstance(ty, Base):
            self.check_sort(where, ty.sort)
            e = dict(env)
            e[ty.v] = ty.sort
            self.check_pred(where, ty.pred, e)
            return
        env = dict(env)
        for (x, a) in ty.params:
            if isinstance(a, Base):
                if a.v != x and x in self.free_vars(a.pred):
                    self.err(where, "refinement of parameter %s refers to %s itself; use the value variable %s" % (x, x, a.v))
                self.check_ty(where + "." + x, a, env)
                env[x] = a.sort
            else:
                self.check_ty(where + "." + x, a, env)
        self.check_ty(where + ".result", ty.ret, env)

    def free_vars(self, p):
        out = set()

        def ex(e):
            k = e["k"]
            if k == "atom":
                if e["e"]["k"] == "var":
                    out.add(e["e"]["v"])
            elif k in ("add", "sub"):
                ex(e["a"]); ex(e["b"])
            elif k == "app":
                out.update(e["args"])

        def pr(p):
            k = p["k"]
            if k in ("and", "or", "imp", "iff"):
                pr(p["a"]); pr(p["b"])
            elif k == "not":
                pr(p["a"])
            elif k in ("forall", "exists"):
                inner = set()
                saved = set(out)
                out.clear()
                pr(p["a"])
                inner = set(out) - set(b for b, _ in p["bs"])
                out.clear(); out.update(saved | inner)
            elif k in ("eq", "numeq", "gt"):
                ex(p["a"]); ex(p["b"])
            elif k in ("beq", "bgt"):
                for s in ("a", "b"):
                    if p[s]["k"] == "var":
                        out.add(p[s]["v"])
        pr(p)
        return out

    def sort_expr(self, where, e, env):
        k = e["k"]
        if k == "atom":
            el = e["e"]
            if el["k"] == "int":
                return "int"
            if el["k"] == "bool":
                return "bool"
            v = el["v"]
            if v not in env:
                self.err(where, "unbound variable %s" % v)
                return None
            return env[v]
        if k in ("add", "sub"):
            a = self.sort_expr(where, e["a"], env)
            b = self.sort_expr(where, e["b"], env)
            if a not in ("int", None) or b not in ("int", None):
                self.err(where, "arithmetic on non-int (%s, %s)" % (a, b))
            return "int"
        if k == "app":
            q = e["q"]["rel"]
            if e["q"]["args"]:
                self.err(where, "relation instantiation %s[...] is not supported" % q)
            if q not in self.spec.quals:
                self.err(where, "undeclared qualifier %s" % q)
                return None
            shape = self.spec.quals[q]
            if len(e["args"]) != len(shape) - 1:
                self.err(where, "qualifier %s expects %d argument(s), got %d" % (q, len(shape) - 1, len(e["args"])))
                return shape[-1]
            for a, s in zip(e["args"], shape):
                if a not in env:
                    self.err(where, "unbound variable %s (argument of %s)" % (a, q))
                elif env[a] != s:
                    self.err(where, "argument %s of %s has sort %s, expected %s" % (a, q, sort_str(env[a]), sort_str(s)))
            return shape[-1]
        self.err(where, "unsupported relational expression %s" % k)
        return None

    def sort_bexpr(self, where, e, env):
        k = e["k"]
        if k == "int":
            return "int"
        if k == "bool":
            return "bool"
        if k == "str":
            return "string"
        if e["v"] not in env:
            self.err(where, "unbound variable %s" % e["v"])
            return None
        return env[e["v"]]

    def check_pred(self, where, p, env):
        k = p["k"]
        if k in ("true", "false"):
            return
        if k == "not":
            return self.check_pred(where, p["a"], env)
        if k in ("and", "or", "imp", "iff"):
            self.check_pred(where, p["a"], env)
            return self.check_pred(where, p["b"], env)
        if k in ("forall", "exists"):
            e = dict(env)
            for (b, t) in p["bs"]:
                s = sort_of_tyd(t)
                self.check_sort(where, s)
                e[b] = s
            return self.check_pred(where, p["a"], e)
        if k in ("eq", "numeq", "gt"):
            a = self.sort_expr(where, p["a"], env)
            b = self.sort_expr(where, p["b"], env)
            if a is None or b is None:
                return
            if k in ("numeq", "gt") and (a != "int" or b != "int"):
                self.err(where, "'%s' needs int operands, got %s, %s" % ("==" if k == "numeq" else ">", sort_str(a), sort_str(b)))
            elif a != b:
                self.err(where, "'=' between sorts %s and %s" % (sort_str(a), sort_str(b)))
            return
        if k in ("beq", "bgt"):
            a = self.sort_bexpr(where, p["a"], env)
            b = self.sort_bexpr(where, p["b"], env)
            if a is None or b is None:
                return
            if k == "bgt" and (a != "int" or b != "int"):
                self.err(where, "[_ > _] needs int operands")
            elif a != b:
                self.err(where, "[_ = _] between sorts %s and %s" % (sort_str(a), sort_str(b)))
            return
        self.err(where, "unsupported predicate form %s" % k)


# --------------------------------------------------------------------------- substitution
def subst_expr(e, m):
    k = e["k"]
    if k == "atom":
        el = e["e"]
        if el["k"] == "var" and el["v"] in m:
            return {"k": "atom", "e": {"k": "var", "v": m[el["v"]]}}
        return e
    if k in ("add", "sub"):
        return {"k": k, "a": subst_expr(e["a"], m), "b": subst_expr(e["b"], m)}
    if k == "app":
        return {"k": "app", "q": e["q"], "args": [m.get(a, a) for a in e["args"]]}
    raise SpecError("subst: unsupported expr %s" % k)


def subst_pred(p, m):
    """Capture-avoiding renaming of free variables (m: name -> name)."""
    if not m:
        return p
    k = p["k"]
    if k in ("true", "false"):
        return p
    if k == "not":
        return {"k": "not", "a": subst_pred(p["a"], m)}
    if k in ("and", "or", "imp", "iff"):
        return {"k": k, "a": subst_pred(p["a"], m), "b": subst_pred(p["b"], m)}
    if k in ("forall", "exists"):
        bound = set(b for b, _ in p["bs"])
        if bound & set(m.values()):
            raise SpecError("variable capture while substituting %s under binder %s" % (m, bound))
        m2 = {x: y for x, y in m.items() if x not in bound}
        return {"k": k, "bs": p["bs"], "a": subst_pred(p["a"], m2)}
    if k in ("eq", "numeq", "gt"):
        return {"k": k, "a": subst_expr(p["a"], m), "b": subst_expr(p["b"], m)}
    if k in ("beq", "bgt"):
        def be(x):
            if x["k"] == "var" and x["v"] in m:
                return {"k": "var", "v": m[x["v"]]}
            return x
        return {"k": k, "a": be(p["a"]), "b": be(p["b"])}
    raise SpecError("subst: unsupported pred %s" % k)


def subst_ty(ty, m):
    if isinstance(ty, Base):
        m2 = {x: y for x, y in m.items() if x != ty.v}
        return Base(ty.v, ty.sort, subst_pred(ty.pred, m2))
    params = []
    m = dict(m)
    for (x, a) in ty.params:
        params.append((x, subst_ty(a, m)))
        m.pop(x, None)
    return Arrow(params, subst_ty(ty.ret, m))


def inst_abstract(p, name, formals, body):
    """Replace every `name(a1..an) = true` in p by body[formals := a1..an]."""
    k = p["k"]
    if k == "eq" and p["a"]["k"] == "app" and p["a"]["q"]["rel"] == name:
        if not (p["b"]["k"] == "atom" and p["b"]["e"] == {"k": "bool", "v": True}):
            raise SpecError("abstract refinement %s must be used as `%s (..) = true`" % (name, name))
        return subst_pred(body, dict(zip(formals, p["a"]["args"])))
    if k in ("true", "false", "beq", "bgt"):
        return p
    if k in ("eq", "numeq", "gt"):
        for s in ("a", "b"):
            if _mentions(p[s], name):
                raise SpecError("abstract refinement %s used in a non-boolean position" % name)
        return p
    if k == "not":
        return {"k": "not", "a": inst_abstract(p["a"], name, formals, body)}
    if k in ("and", "or", "imp", "iff"):
        return {"k": k, "a": inst_abstract(p["a"], name, formals, body),
                "b": inst_abstract(p["b"], name, formals, body)}
    if k in ("forall", "exists"):
        return {"k": k, "bs": p["bs"], "a": inst_abstract(p["a"], name, formals, body)}
    raise SpecError("inst_abstract: %s" % k)


def _mentions(e, name):
    if e["k"] == "app":
        return e["q"]["rel"] == name
    if e["k"] in ("add", "sub"):
        return _mentions(e["a"], name) or _mentions(e["b"], name)
    return False


def inst_abstract_ty(ty, name, formals, body):
    if isinstance(ty, Base):
        return Base(ty.v, ty.sort, inst_abstract(ty.pred, name, formals, body))
    return Arrow([(x, inst_abstract_ty(a, name, formals, body)) for (x, a) in ty.params],
                 inst_abstract_ty(ty.ret, name, formals, body))


# --------------------------------------------------------------------------- concrete evaluation
class EvalError(Exception):
    pass


def ev_expr(e, env, Q):
    k = e["k"]
    if k == "atom":
        el = e["e"]
        if el["k"] in ("int", "bool"):
            return el["v"]
        return env[el["v"]]
    if k == "add":
        return ev_expr(e["a"], env, Q) + ev_expr(e["b"], env, Q)
    if k == "sub":
        return ev_expr(e["a"], env, Q) - ev_expr(e["b"], env, Q)
    if k == "app":
        q = e["q"]["rel"]
        if q not in Q:
            raise EvalError("no concrete interpretation for qualifier %s" % q)
        return Q[q](*[env[a] for a in e["args"]])
    raise EvalError(k)


def ev_bexpr(e, env):
    if e["k"] in ("int", "bool"):
        return e["v"]
    if e["k"] == "str":
        return e["v"]
    return env[e["v"]]


def _flatten_conj(p):
    if p["k"] == "and":
        return _flatten_conj(p["a"]) + _flatten_conj(p["b"])
    return [p]


def _expr_vars(e):
    k = e["k"]
    if k == "atom":
        return {e["e"]["v"]} if e["e"]["k"] == "var" else set()
    if k in ("add", "sub"):
        return _expr_vars(e["a"]) | _expr_vars(e["b"])
    if k == "app":
        return set(e["args"])
    return set()


def _defining_eqs(conjs, b):
    """Conjuncts of the form b == e / e == b / b = e / [b = y] usable to compute binder b."""
    out = []
    for c in conjs:
        if c["k"] in ("numeq", "eq"):
            for s, o in (("a", "b"), ("b", "a")):
                x = c[s]
                if x["k"] == "atom" and x["e"]["k"] == "var" and x["e"]["v"] == b:
                    out.append(c[o])
        elif c["k"] == "beq":
            for s, o in (("a", "b"), ("b", "a")):
                if c[s]["k"] == "var" and c[s]["v"] == b:
                    oth = c[o]
                    if oth["k"] == "var":
                        out.append({"k": "atom", "e": {"k": "var", "v": oth["v"]}})
                    elif oth["k"] in ("int", "bool"):
                        out.append({"k": "atom", "e": oth})
    return out


def ev_pred(p, env, Q, dom):
    k = p["k"]
    if k == "true":
        return True
    if k == "false":
        return False
    if k == "not":
        return not ev_pred(p["a"], env, Q, dom)
    if k == "and":
        return ev_pred(p["a"], env, Q, dom) and ev_pred(p["b"], env, Q, dom)
    if k == "or":
        return ev_pred(p["a"], env, Q, dom) or ev_pred(p["b"], env, Q, dom)
    if k == "imp":
        return (not ev_pred(p["a"], env, Q, dom)) or ev_pred(p["b"], env, Q, dom)
    if k == "iff":
        return ev_pred(p["a"], env, Q, dom) == ev_pred(p["b"], env, Q, dom)
    if k == "eq" or k == "numeq":
        return ev_expr(p["a"], env, Q) == ev_expr(p["b"], env, Q)
    if k == "gt":
        return ev_expr(p["a"], env, Q) > ev_expr(p["b"], env, Q)
    if k == "beq":
        return ev_bexpr(p["a"], env) == ev_bexpr(p["b"], env)
    if k == "bgt":
        return ev_bexpr(p["a"], env) > ev_bexpr(p["b"], env)
    if k in ("forall", "exists"):
        binders = [(b, sort_of_tyd(t)) for b, t in p["bs"]]
        body = p["a"]
        if k == "forall":
            guard_conjs = _flatten_conj(body["a"]) if body["k"] == "imp" else []
        else:
            guard_conjs = _flatten_conj(body)
        return _ev_quant(k, binders, body, guard_conjs, env, Q, dom)
    raise EvalError(k)


def _ev_quant(k, binders, body, conjs, env, Q, dom):
    """Bounded quantifier evaluation. Binders that are *defined* by an equality in the
    guard (forall) / body (exists) are computed instead of enumerated, which keeps the
    check exact for the `\\(k:int). k == e => ...` idiom used throughout the specs."""
    if not binders:
        return ev_pred(body, env, Q, dom)
    bound_names = set(b for b, _ in binders)
    for i, (b, s) in enumerate(binders):
        for d in _defining_eqs(conjs, b):
            if _expr_vars(d) & (bound_names - {b}):
                continue
            try:
                val = ev_expr(d, env, Q)
            except KeyError:
                continue
            rest = binders[:i] + binders[i + 1:]
            env2 = dict(env)
            env2[b] = val
            return _ev_quant(k, rest, body, conjs, env2, Q, dom)
    b, s = binders[0]
    rest = binders[1:]
    for val in dom(s):
        env2 = dict(env)
        env2[b] = val
        r = _ev_quant(k, rest, body, conjs, env2, Q, dom)
        if k == "forall" and not r:
            return False
        if k == "exists" and r:
            return True
    return k == "forall"


class Pool:
    """Finite domains per sort for bounded quantifier evaluation."""

    NO_CLOSE = set()   # qualifiers excluded from the closure (set per suite)

    def __init__(self, decompose, Q, quals, funcs=()):
        self.funcs = list(funcs)   # concrete int functions in scope (HO arguments)
        self.vals = {}
        self.decompose = decompose
        self.Q = Q
        self.quals = quals

    def add(self, s, v):
        st = self.vals.setdefault(s, [])
        if v in st:
            return
        st.append(v)
        if isinstance(s, tuple):
            for x in v:
                self.add(s[1], x)
        for (s2, v2) in self.decompose(s, v):
            self.add(s2, v2)

    def close(self):
        ints = set(x for x in self.vals.get("int", []) if isinstance(x, int))
        maxlen = max([len(v) for s, vs in self.vals.items() if isinstance(s, tuple) for v in vs] + [0])
        for i in range(-1, maxlen + 3):
            ints.add(i)
        for x in list(ints):
            ints.update((x - 1, x + 1))
        for f in self.funcs:
            for x in list(ints):
                try:
                    y = f(x)
                except Exception:
                    continue
                if isinstance(y, int) and not isinstance(y, bool):
                    ints.add(y)
        for x in ints:
            self.add("int", x)
        self.add("bool", True)
        self.add("bool", False)
        # one round of qualifier applications (bounded)
        new = []
        for q, shape in self.quals.items():
            if q not in self.Q or q in self.NO_CLOSE:
                continue
            args = [self.vals.get(s, []) for s in shape[:-1]]
            n = 1
            for a in args:
                n *= max(1, len(a))
            if n > 4000 or not all(args):
                continue
            for combo in itertools.product(*args):
                try:
                    new.append((shape[-1], self.Q[q](*combo)))
                except Exception:
                    pass
        for s, v in new:
            if s == "int" or s == "bool" or not isinstance(s, tuple):
                self.add(s, v)
        return self

    def __call__(self, s):
        return list(self.vals.get(s, []))


# --------------------------------------------------------------------------- solutions
def parse_sexpr(src):
    toks = re.findall(r"\(|\)|[^\s()]+", src)
    pos = [0]

    def rd():
        t = toks[pos[0]]
        pos[0] += 1
        if t == "(":
            out = []
            while toks[pos[0]] != ")":
                out.append(rd())
            pos[0] += 1
            return out
        if re.fullmatch(r"-?\d+", t):
            return int(t)
        return t
    e = rd()
    if pos[0] != len(toks):
        raise SpecError("trailing tokens in solution: %s" % src)
    return e


class FunVal:
    """A function value for the VC generator: remaining params + result, with the
    function's own abstract refinements still open (instantiated at application)."""

    def __init__(self, name, ty, absparams, done_args=None):
        self.name, self.ty, self.absparams = name, ty, list(absparams)
        self.done = done_args or []


# --------------------------------------------------------------------------- concrete runner
class Precondition(Exception):
    pass


def run_solution(sol, inputs, spec, impl, Q, dom_factory, check_pre=True):
    """Execute an ANF solution concretely. inputs: name -> value. impl: lib name -> python fn.
    Checks each library precondition on the way (raises Precondition)."""
    env = dict(inputs)

    def val(a):
        if isinstance(a, int):
            return a
        if a in env:
            return env[a]
        if a in impl:
            if isinstance(spec.lib.get(a), Base):
                return impl[a]
            return _Partial(a, [])
        raise EvalError("unbound %s" % a)

    def call(fn, args):
        f = val(fn) if isinstance(fn, str) else fn
        if isinstance(f, _Partial):
            allargs = f.args + args
            ty = spec.lib[f.name]
            if len(allargs) < len(ty.params):
                return _Partial(f.name, allargs)
            if check_pre:
                penv = {}
                for (x, a), v in zip(ty.params, allargs):
                    if isinstance(a, Base):
                        e2 = dict(penv)
                        e2[a.v] = v
                        pool = dom_factory(e2, {**{y: aa.sort for (y, aa) in ty.params if isinstance(aa, Base)}, a.v: a.sort})
                        if not ev_pred(a.pred, e2, Q, pool):
                            raise Precondition("%s: precondition on %s violated" % (f.name, x))
                    penv[x] = v
            return impl[f.name](*[_callable(v) for v in allargs])
        if callable(f):
            return f(*args)
        raise EvalError("not a function: %s" % fn)

    def _callable(v):
        if isinstance(v, _Partial):
            return lambda *xs: call(v, list(xs))
        return v

    def go(e):
        if isinstance(e, int):
            return e
        if isinstance(e, str):
            return _callable(val(e))
        if e[0] == "let":
            _, x, rhs, body = e
            env[x] = go(rhs)
            return go(body)
        if e[0] == "if":
            c = go(e[1])
            return go(e[2]) if c else go(e[3])
        return call(e[0], [val(a) if isinstance(a, str) else a for a in e[1:]])
    return go(sol)


class _Partial:
    def __init__(self, name, args):
        self.name, self.args = name, args


# --------------------------------------------------------------------------- SMT
def smt_sort(s):
    if s == "int":
        return "Int"
    if s == "bool":
        return "Bool"
    if isinstance(s, tuple):
        return "L_" + smt_sort(s[1])
    return "S_" + s


def collect_sorts(s, acc):
    if s in ("int", "bool"):
        return
    acc.add(s)
    if isinstance(s, tuple):
        collect_sorts(s[1], acc)


class SMT:
    def __init__(self, spec):
        self.spec = spec
        self.sorts = set()
        for q, shape in spec.quals.items():
            for s in shape:
                collect_sorts(s, self.sorts)
        self.consts = {}   # smt name -> sort
        self.timeout = 20

    def name(self, v):
        if v.startswith("@"):
            return "p_" + re.sub(r"[^A-Za-z0-9_]", "_", v[1:])
        return "b_" + re.sub(r"[^A-Za-z0-9_']", "_", v).replace("'", "_q")

    sub = {}

    def var(self, v):
        if v in self.sub:
            return self.expr(self.sub[v])
        return self.name(v)

    def expr(self, e):
        k = e["k"]
        if k == "atom":
            el = e["e"]
            if el["k"] == "int":
                return str(el["v"]) if el["v"] >= 0 else "(- %d)" % -el["v"]
            if el["k"] == "bool":
                return "true" if el["v"] else "false"
            return self.var(el["v"])
        if k == "add":
            return "(+ %s %s)" % (self.expr(e["a"]), self.expr(e["b"]))
        if k == "sub":
            return "(- %s %s)" % (self.expr(e["a"]), self.expr(e["b"]))
        if k == "app":
            return "(q_%s %s)" % (e["q"]["rel"], " ".join(self.var(a) for a in e["args"]))
        raise SpecError(k)

    def bexpr(self, e):
        if e["k"] == "int":
            return str(e["v"]) if e["v"] >= 0 else "(- %d)" % -e["v"]
        if e["k"] == "bool":
            return "true" if e["v"] else "false"
        if e["k"] == "str":
            raise SpecError("string literals are not supported in VCs")
        return self.var(e["v"])

    def pred(self, p):
        k = p["k"]
        if k == "true":
            return "true"
        if k == "false":
            return "false"
        if k == "not":
            return "(not %s)" % self.pred(p["a"])
        if k in ("and", "or"):
            return "(%s %s %s)" % (k, self.pred(p["a"]), self.pred(p["b"]))
        if k == "imp":
            return "(=> %s %s)" % (self.pred(p["a"]), self.pred(p["b"]))
        if k == "iff":
            return "(= %s %s)" % (self.pred(p["a"]), self.pred(p["b"]))
        if k in ("eq", "numeq"):
            return "(= %s %s)" % (self.expr(p["a"]), self.expr(p["b"]))
        if k == "gt":
            return "(> %s %s)" % (self.expr(p["a"]), self.expr(p["b"]))
        if k == "beq":
            return "(= %s %s)" % (self.bexpr(p["a"]), self.bexpr(p["b"]))
        if k == "bgt":
            return "(> %s %s)" % (self.bexpr(p["a"]), self.bexpr(p["b"]))
        if k in ("forall", "exists"):
            return self.quant(p)
        raise SpecError(k)

    # -- one-point rule: forall x. (x = e /\ A) => B  ~>  (A => B)[e/x]
    #                    exists x. x = e /\ A        ~>  A[e/x]
    # (equivalence-preserving; it only gives z3 good instantiation triggers)
    def quant(self, p):
        k = p["k"]
        binders = [(b, sort_of_tyd(t)) for b, t in p["bs"]]
        body = p["a"]
        if k == "forall":
            conjs = _flatten_conj(body["a"]) if body["k"] == "imp" else []
        else:
            conjs = _flatten_conj(body)
        saved = dict(self.sub)
        names = [b for b, _ in binders]
        # shadowing: binders hide outer substitutions of the same name
        for b in names:
            self.sub.pop(b, None)
        chosen = set()
        progress = True
        while progress:
            progress = False
            for b in names:
                if b in chosen:
                    continue
                d = self.definition(conjs, b)
                if d is None:
                    continue
                if b in self.expanded_vars(d):
                    continue
                self.sub[b] = d
                chosen.add(b)
                progress = True
        rest = [(b, s) for b, s in binders if b not in chosen]
        bs = []
        for b, s in rest:
            collect_sorts(s, self.sorts)
            bs.append("(%s %s)" % (self.name(b), smt_sort(s)))
        inner = self.pred(body)
        self.sub = saved
        if not bs:
            return inner
        return "(%s (%s) %s)" % (k, " ".join(bs), inner)

    def expanded_vars(self, e, depth=0):
        if depth > 50:
            return {"__cycle__"}
        out = set()
        for v in _expr_vars(e):
            if v in self.sub:
                out |= self.expanded_vars(self.sub[v], depth + 1)
            else:
                out.add(v)
        return out

    def definition(self, conjs, b):
        for c in conjs:
            if c["k"] in ("numeq", "eq"):
                for s, o in (("a", "b"), ("b", "a")):
                    x = c[s]
                    if x["k"] == "atom" and x["e"]["k"] == "var" and x["e"]["v"] == b and b not in _expr_vars(c[o]):
                        return c[o]
                if c["k"] == "numeq":
                    iso = _isolate(c["a"], c["b"], b)
                    if iso is not None:
                        return iso
            elif c["k"] == "beq":
                for s, o in (("a", "b"), ("b", "a")):
                    if c[s]["k"] == "var" and c[s]["v"] == b:
                        oth = c[o]
                        if oth["k"] == "var" and oth["v"] != b:
                            return {"k": "atom", "e": {"k": "var", "v": oth["v"]}}
                        if oth["k"] in ("int", "bool"):
                            return {"k": "atom", "e": oth}
        return None

    def preamble(self):
        out = ["(set-option :smt.mbqi true)", "(set-option :timeout %d)" % (self.timeout * 1000)]
        for s in sorted(self.sorts, key=str):
            out.append("(declare-sort %s 0)" % smt_sort(s))
        for q, shape in sorted(self.spec.quals.items()):
            out.append("(declare-fun q_%s (%s) %s)" % (q, " ".join(smt_sort(s) for s in shape[:-1]), smt_sort(shape[-1])))
        for c, s in sorted(self.consts.items()):
            out.append("(declare-const %s %s)" % (c, smt_sort(s)))
        return out

    def valid(self, facts, goal):
        """Is (facts => goal) valid? Returns 'valid' | 'invalid' | 'unknown'."""
        body = [self.pred(f) for f in facts]
        g = self.pred(goal)
        lines = self.preamble() + ["(assert %s)" % b for b in body] + ["(assert (not %s))" % g, "(check-sat)"]
        src = "\n".join(lines) + "\n"
        with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as fh:
            fh.write(src)
            fn = fh.name
        if os.environ.get("HEGEL_DUMP"):
            SMT.dumped = getattr(SMT, "dumped", 0) + 1
            with open(os.path.join(os.environ["HEGEL_DUMP"], "q%03d.smt2" % SMT.dumped), "w") as fh:
                fh.write(src)
        try:
            r = subprocess.run(["z3", "-T:%d" % (self.timeout + 5), fn], capture_output=True, text=True)
        finally:
            os.unlink(fn)
        out = r.stdout.strip().splitlines()
        res = out[0] if out else r.stderr
        if res == "unsat":
            return "valid"
        if res == "sat":
            return "invalid"
        if res.startswith("(error"):
            raise SpecError("z3 error: %s\n%s" % (r.stdout, src))
        return "unknown"


def _lin_terms(e, sign, out):
    if e["k"] == "add":
        _lin_terms(e["a"], sign, out)
        _lin_terms(e["b"], sign, out)
    elif e["k"] == "sub":
        _lin_terms(e["a"], sign, out)
        _lin_terms(e["b"], -sign, out)
    else:
        out.append((sign, e))


def _isolate(lhs, rhs, b):
    """Solve the linear equation lhs == rhs for the int variable b, if b occurs exactly
    once as a top-level summand (and nowhere else)."""
    terms = []
    _lin_terms(lhs, 1, terms)
    _lin_terms(rhs, -1, terms)
    hits = [(s, t) for s, t in terms if t["k"] == "atom" and t["e"] == {"k": "var", "v": b}]
    if len(hits) != 1:
        return None
    others = [(s, t) for s, t in terms if not (t["k"] == "atom" and t["e"] == {"k": "var", "v": b})]
    if any(b in _expr_vars(t) for _, t in others):
        return None
    sb = hits[0][0]
    acc = {"k": "atom", "e": {"k": "int", "v": 0}}
    for s, t in others:
        acc = {"k": "add" if -sb * s > 0 else "sub", "a": acc, "b": t}
    return acc


TRUE = {"k": "true"}


def var_atom(v):
    return {"k": "atom", "e": {"k": "var", "v": v}}


def verify_solution(spec, sol, goal_ty, report):
    """Refinement type-check `sol` against goal_ty using only the library specs.
    report(kind, msg) receives 'ok' / 'fail' / 'unknown' obligations."""
    smt = SMT(spec)
    counter = [0]

    def fresh(x):
        counter[0] += 1
        return "@%s_%d" % (re.sub(r"[^A-Za-z0-9_]", "_", x), counter[0])

    env = {}       # program var -> ('base', smtname, sort) | ('fun', FunVal)
    facts = []
    for (x, a) in goal_ty.params:
        if isinstance(a, Base):
            n = fresh(x)
            smt.consts[smt.name(n)] = a.sort
            collect_sorts(a.sort, smt.sorts)
            facts.append(subst_pred(a.pred, {a.v: n, **{y: env[y][1] for y in env if env[y][0] == 'base'}}))
            env[x] = ("base", n, a.sort)
        else:
            m = {y: env[y][1] for y in env if env[y][0] == 'base'}
            env[x] = ("fun", FunVal(x, subst_ty(a, m), []))
    results = {"ok": 0, "fail": 0, "unknown": 0}

    global_facts = []

    def oblig(fs, g, what):
        r = smt.valid(global_facts + list(fs), g)
        kind = {"valid": "ok", "invalid": "fail", "unknown": "unknown"}[r]
        results[kind] += 1
        report(kind, what)

    consts = {}

    def lookup(a):
        if isinstance(a, int):
            return ("int", a)
        if a in env:
            return env[a]
        if a in spec.lib:
            t = spec.lib[a]
            if isinstance(t, Base):
                if a not in consts:
                    n = fresh(a)
                    smt.consts[smt.name(n)] = t.sort
                    collect_sorts(t.sort, smt.sorts)
                    global_facts.append(subst_pred(t.pred, {t.v: n}))
                    consts[a] = ("base", n, t.sort)
                return consts[a]
            return ("fun", FunVal(a, t, spec.absparams[a]))
        raise SpecError("unbound name %s in solution" % a)

    def atom_name(a, fs):
        """SMT-level name for a base atom (ints become fresh consts with an equation)."""
        if isinstance(a, int):
            n = fresh("lit")
            smt.consts[smt.name(n)] = "int"
            fs.append({"k": "numeq", "a": var_atom(n), "b": {"k": "atom", "e": {"k": "int", "v": a}}})
            return n, "int"
        b = lookup(a)
        if b[0] != "base":
            raise SpecError("%s is a function, expected a base value" % a)
        return b[1], b[2]

    def fun_type_of(fv):
        """Arrow type of a function value, as (params, ret) with absparams still open."""
        return fv.ty

    def apply(fv, args, fs, what):
        """Check an application; return ('base', name, sort) or ('fun', FunVal), and facts."""
        ty = fv.ty
        if not isinstance(ty, Arrow):
            raise SpecError("%s is not a function" % fv.name)
        absp = list(fv.absparams)
        nparams = len(ty.params)
        if len(args) > nparams:
            raise SpecError("%s applied to too many arguments" % fv.name)
        m = {}
        for i, a in enumerate(args):
            x, pty = ty.params[i]
            if isinstance(pty, Base):
                n, s = atom_name(a, fs)
                if s != pty.sort:
                    raise SpecError("%s: argument %s has sort %s, expected %s" % (fv.name, a, sort_str(s), sort_str(pty.sort)))
                pre = subst_pred(pty.pred, {**m, pty.v: n})
                if pre["k"] != "true":
                    oblig(list(fs), pre, "%s: precondition of %s.%s" % (what, fv.name, x))
                m[x] = n
            else:
                actual = lookup(a)
                if actual[0] != "fun":
                    raise SpecError("%s: argument %s must be a function" % (fv.name, a))
                afv = actual[1]
                ftyp = subst_ty(pty, m)  # m holds base params only
                # abstract refinement instantiation: formal result is exactly `p(..) = true`
                r = ftyp.ret
                inst = None
                if (r.pred["k"] == "eq" and r.pred["a"]["k"] == "app" and r.pred["a"]["q"]["rel"] in absp):
                    pname = r.pred["a"]["q"]["rel"]
                    if not isinstance(afv.ty, Arrow) or len(afv.ty.params) != len(ftyp.params) or afv.absparams:
                        raise SpecError("cannot instantiate %s with %s" % (pname, a))
                    # actual: (y1..yn) -> {w | psi}; formals of p are the qualifier args
                    qargs = r.pred["a"]["args"]
                    amap = {}
                    for (fx, _), (ax, _) in zip(ftyp.params, afv.ty.params):
                        amap[ax] = fx
                    amap[afv.ty.ret.v] = r.v
                    psi = subst_pred(afv.ty.ret.pred, amap)
                    inst = (pname, qargs, psi)
                    absp.remove(pname)
                else:
                    # plain higher-order subtyping: same arity, contravariant args, covariant result
                    if len(afv.ty.params) != len(ftyp.params):
                        raise SpecError("arity mismatch passing %s to %s" % (a, fv.name))
                    hm = {}
                    hfacts = list(fs)
                    fm = {}
                    for (fx, fa), (ax, aa) in zip(ftyp.params, afv.ty.params):
                        n = fresh(fx)
                        smt.consts[smt.name(n)] = fa.sort
                        hfacts.append(subst_pred(fa.pred, {**fm, fa.v: n}))
                        pre = subst_pred(aa.pred, {**hm, aa.v: n})
                        if pre["k"] != "true":
                            oblig(list(hfacts), pre, "%s: argument %s of %s (contravariance)" % (what, a, fv.name))
                        fm[fx] = n
                        hm[ax] = n
                    rn = fresh("r")
                    smt.consts[smt.name(rn)] = ftyp.ret.sort
                    hfacts.append(subst_pred(afv.ty.ret.pred, {**hm, afv.ty.ret.v: rn}))
                    oblig(hfacts, subst_pred(ftyp.ret.pred, {**fm, ftyp.ret.v: rn}),
                          "%s: function argument %s of %s (result)" % (what, a, fv.name))
                if inst:
                    ty = inst_abstract_ty(ty, *inst)
        # remaining type
        if len(args) < nparams:
            bm = dict(m)
            rest = Arrow([(x, subst_ty(t, bm)) for (x, t) in ty.params[len(args):]], subst_ty(ty.ret, bm))
            return ("fun", FunVal(fv.name + "_partial", rest, absp))
        ret = ty.ret
        if isinstance(ret, Arrow):
            raise SpecError("library functions returning functions are not supported")
        n = fresh("res")
        smt.consts[smt.name(n)] = ret.sort
        collect_sorts(ret.sort, smt.sorts)
        fs.append(subst_pred(ret.pred, {**m, ret.v: n}))
        return ("base", n, ret.sort)

    def go(e, fs, path):
        if isinstance(e, (int, str)):
            n, s = atom_name(e, fs)
            g = goal_ty.ret
            if s != g.sort:
                raise SpecError("result sort %s, goal expects %s" % (sort_str(s), sort_str(g.sort)))
            # vacuity guard: the path facts (library posts + branch conditions) must be satisfiable
            vac = smt.valid(global_facts + list(fs), {"k": "false"})
            if vac == "valid":
                results["fail"] += 1
                report("fail", "%s: path facts are contradictory (vacuous proof)" % path)
            elif vac == "unknown":
                results["unknown"] += 1
                report("unknown", "%s: could not establish that the path facts are consistent" % path)
            oblig(list(fs), subst_pred(g.pred, {**{y: env[y][1] for y in env if env[y][0] == "base" and y in goal_params}, g.v: n}),
                  "%s: goal postcondition" % path)
            return
        if e[0] == "let":
            _, x, rhs, body = e
            if x in env:
                raise SpecError("solution rebinds %s" % x)
            fv = lookup(rhs[0])
            if fv[0] != "fun":
                raise SpecError("%s is not a function" % rhs[0])
            env[x] = apply(fv[1], rhs[1:], fs, path)
            go(body, list(fs), path)
            return
        if e[0] == "if":
            n, s = atom_name(e[1], fs)
            if s != "bool":
                raise SpecError("if-condition %s is not bool" % e[1])
            c = var_atom(n)
            saved = dict(env)
            go(e[2], fs + [{"k": "eq", "a": c, "b": {"k": "atom", "e": {"k": "bool", "v": True}}}], path + "/then")
            env.clear(); env.update(saved)
            go(e[3], fs + [{"k": "eq", "a": c, "b": {"k": "atom", "e": {"k": "bool", "v": False}}}], path + "/else")
            env.clear(); env.update(saved)
            return
        t = "__ret%d" % counter[0]
        go(["let", t, e, t], fs, path)

    goal_params = set(x for x, _ in goal_ty.params)
    go(sol, facts, "main")
    return results
