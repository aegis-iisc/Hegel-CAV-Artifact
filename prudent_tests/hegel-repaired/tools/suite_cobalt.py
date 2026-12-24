"""RQ2 suite (Fig. 22 of the paper / tech report): 9 stateful database queries adapted
from Cobalt (newsletter "NL*" and firewall "FW*" databases), in explicit state-passing
style over the shared library tools/lib_cobalt.spec.

Newsletter database [nlrecord]: one record per (newsletter n, user u) with flags
  subscribed, cs (subscription confirmed), cu (unsubscription confirmed);
  per-user flags promo (opted in for promotions) and email (e-mail on file);
  per-newsletter article lists.
Library protocol (from the Cobalt++ notes and the synthesized NLRRemove program of the
technical report, Fig. 23):
  insert -> confirmS -> subscribe        (subscribing)
  confirmU -> unsubscribe -> remove      (leaving)
  read requires a subscription; remove requires the e-mail to be cleared
  (clear_email) unless the user opted in for promotions; add_email requires promo.
Firewall database: devices dt : [int], connections + central flags sr : [srpair];
  invariant UCENT: at most one central device; WFC: centrals are devices.
  invert and mk_central require that no device is central (so a central device has
  to be removed and restored around an inversion).
"""

import random

NAME = "Cobalt+"
LIB = "lib_cobalt.spec"
NO_CLOSE = set()

NLS = ("n1", "n2", "n3")
USERS = ("u1", "u2")
ARTS = ("a1", "a2", "a3")


class Ctx:
    def __init__(self, rnd):
        pass

    def arrow_candidates(self):
        return []


# ----------------------------------------------------------------------------- model
def _rec(d, n, u):
    for r in d[0]:
        if r[0] == n and r[1] == u:
            return r
    return None


def _set_rec(d, n, u, new):
    recs = [r for r in d[0] if not (r[0] == n and r[1] == u)]
    if new is not None:
        recs.append(new)
    return (tuple(sorted(recs)),) + d[1:]


def _flag(d, n, u, i):
    r = _rec(d, n, u)
    return bool(r and r[i])


def _upd(d, n, u, **kw):
    r = _rec(d, n, u)
    idx = {"sub": 2, "cs": 3, "cu": 4}
    r = list(r)
    for k, v in kw.items():
        r[idx[k]] = v
    return _set_rec(d, n, u, tuple(r))


def _users(d, i, u, add):
    s = set(d[i])
    (s.add if add else s.discard)(u)
    d = list(d)
    d[i] = tuple(sorted(s))
    return tuple(d)


def quals(ctx):
    return {
        "nlmem": lambda d, n, u: _rec(d, n, u) is not None,
        "subscribed": lambda d, n, u: _flag(d, n, u, 2),
        "cs": lambda d, n, u: _flag(d, n, u, 3),
        "cu": lambda d, n, u: _flag(d, n, u, 4),
        "promo": lambda d, u: u in d[1],
        "email": lambda d, u: u in d[2],
        "articles": lambda d, n: dict(d[3])[n],
        "rfst": lambda x: x[0], "rsnd": lambda x: x[1],
        "device": lambda dt, x: x in dt,
        "cansend": lambda sr, a, b: (a, b) in sr[0],
        "central": lambda sr, x: x in sr[1],
        "fwsr": lambda x: x[0], "fwdt": lambda x: x[1],
    }


def impls(ctx):
    return {
        "is_member": lambda d, n, u: _rec(d, n, u) is not None,
        "is_subscribed": lambda d, n, u: _flag(d, n, u, 2),
        "promotions": lambda d, u: u in d[1],
        "has_sub": lambda d, u: any(r[1] == u and r[2] for r in d[0]),
        "sub_of": lambda u, d: next(r[0] for r in d[0] if r[1] == u and r[2]),
        "eqnl": lambda a, b: a == b,
        "insert": lambda d, n, u: _set_rec(d, n, u, (n, u, False, False, False)),
        "confirmS": lambda d, n, u: _upd(d, n, u, cs=True),
        "subscribe": lambda d, n, u: _upd(d, n, u, sub=True, cs=False),
        "confirmU": lambda d, n, u: _upd(d, n, u, cu=True),
        "unsubscribe": lambda d, n, u: _upd(d, n, u, sub=False, cu=False),
        "remove": lambda d, n, u: _set_rec(d, n, u, None),
        "add_email": lambda d, u: _users(d, 2, u, True),
        "clear_email": lambda d, u: _users(d, 2, u, False),
        "read": lambda d, n, u: dict(d[3])[n],
        "mkres": lambda a, d: (a, d),
        "is_device": lambda dt, x: x in dt,
        "is_central": lambda sr, x: x in sr[1],
        "has_central": lambda sr: len(sr[1]) > 0,
        "get_central": lambda sr: min(sr[1]),
        "eqd": lambda a, b: a == b,
        "add_device": lambda dt, x: tuple(sorted(set(dt) | {x})),
        "del_device": lambda sr, dt, x: tuple(y for y in dt if y != x),
        "disconnect": lambda sr, x: (frozenset(pq for pq in sr[0] if x not in pq), sr[1]),
        "add_pair": lambda sr, dt, a, b: (sr[0] | {(a, b)}, sr[1]),
        "connect_all": lambda sr, dt, x: (sr[0] | {(x, y) for y in dt} | {(y, x) for y in dt}, sr[1]),
        "mk_central": lambda sr, dt, x: (sr[0], frozenset({x})),
        "remove_central": lambda sr, x: (sr[0], sr[1] - {x}),
        "invert": lambda sr: (frozenset((b, a) for a, b in sr[0]), sr[1]),
        "mkfw": lambda sr, dt: (sr, dt),
    }


def decompose(sort, v):
    if sort == ("list", "nlrecord"):
        return ([("nl", n) for n in NLS] + [("user", u) for u in USERS]
                + [(("list", "string"), a) for _, a in v[3]])
    if sort == ("list", "srpair"):
        out = [("int", x) for pq in v[0] for x in pq] + [("int", x) for x in v[1]]
        return out
    if sort == "fwstate":
        return [(("list", "srpair"), v[0]), (("list", "int"), v[1])]
    if sort == "rpair":
        return [(("list", "string"), v[0]), (("list", "nlrecord"), v[1])]
    return []


def gen(sort, rnd, ctx):
    if sort == "nl":
        return rnd.choice(NLS)
    if sort == "user":
        return rnd.choice(USERS)
    if sort == "int":
        return rnd.randint(0, 4)
    if sort == "bool":
        return rnd.random() < 0.5
    if sort == ("list", "int"):
        return tuple(sorted(x for x in range(5) if rnd.random() < 0.5))
    if sort == ("list", "string"):
        return tuple(rnd.choice(ARTS) for _ in range(rnd.randint(0, 2)))
    if sort == ("list", "srpair"):
        pairs = frozenset((a, b) for a in range(5) for b in range(5) if rnd.random() < 0.15)
        r = rnd.random()
        cent = frozenset() if r < 0.4 else frozenset({rnd.randint(0, 4)}) if r < 0.9 else \
            frozenset({rnd.randint(0, 4), rnd.randint(0, 4)})
        return (pairs, cent)
    if sort == ("list", "nlrecord"):
        recs = []
        for n in NLS:
            for u in USERS:
                if rnd.random() < 0.5:
                    sub = rnd.random() < 0.5
                    recs.append((n, u, sub, rnd.random() < 0.3, rnd.random() < 0.3))
        promo = tuple(u for u in USERS if rnd.random() < 0.5)
        email = tuple(u for u in USERS if rnd.random() < 0.5)
        arts = tuple((n, tuple(rnd.choice(ARTS) for _ in range(rnd.randint(0, 2)))) for n in NLS)
        return (tuple(sorted(recs)), promo, email, arts)
    raise ValueError(sort)


# ----------------------------------------------------------------------------- goals
B = []


def bench(name, family, desc, goal, sol, negs=(), note="", accept=None):
    B.append(dict(name=name, family=family, desc=desc, hplus="", goal=goal, sol=sol,
                  negs=list(negs), note=note, accept=accept or {}))


OTHERS = r"""(\(n2 : nl), (u2 : user). (not ([n2 = n] /\ [u2 = u])) =>
            ((nlmem (%(v)s, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (%(v)s, n2, u2) = true <=> subscribed (d, n2, u2) = true)))"""
OTHER_USERS = r"""(\(n2 : nl), (u2 : user). (not [u2 = u]) =>
            ((nlmem (%(v)s, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (%(v)s, n2, u2) = true <=> subscribed (d, n2, u2) = true)))"""
INV = r"""(\(n1 : nl), (n2 : nl), (u2 : user). (subscribed (%(v)s, n1, u2) = true /\ subscribed (%(v)s, n2, u2) = true) => [n1 = n2])"""
EMAIL_KEPT = r"""(promo (%(v)s, u) = true <=> promo (d, u) = true) /\
        (promo (%(v)s, u) = true => email (%(v)s, u) = true) /\
        (promo (%(v)s, u) = false => (email (%(v)s, u) = true <=> email (d, u) = true))"""
EMAIL_CLEARED = r"""(promo (%(v)s, u) = true <=> promo (d, u) = true) /\
        (promo (%(v)s, u) = false => email (%(v)s, u) = false) /\
        (promo (%(v)s, u) = true => (email (%(v)s, u) = true <=> email (d, u) = true))"""


def promo_step(db):
    return "(let p (promotions %s u) (if p (add_email %s u) %s))" % (db, db, db)


def sub_flow(db):
    return ("(let m (is_member %(d)s n u) (if m (let a1 (confirmS %(d)s n u) (let a2 (subscribe a1 n u) %(p)s))"
            " (let a0 (insert %(d)s n u) (let a1 (confirmS a0 n u) (let a2 (subscribe a1 n u) %(p)s)))))"
            % {"d": db, "p": promo_step("a2")})


def leave_flow(db, k, subscribed=False):
    """unsubscribe (if needed) and remove (n,u) from db, clearing the e-mail unless promo;
    k(db') builds the final result."""
    def rm(x):
        return ("(let p (promotions %(x)s u) (if p (let r1 (remove %(x)s n u) %(k1)s)"
                " (let c1 (clear_email %(x)s u) (let r2 (remove c1 n u) %(k2)s))))"
                % {"x": x, "k1": k("r1"), "k2": k("r2")})
    if subscribed:   # the caller's precondition guarantees a subscription: no test needed
        return "(let d1 (confirmU %(d)s n u) (let d2 (unsubscribe d1 n u) %(r2)s))" % {"d": db, "r2": rm("d2")}
    return ("(let b (is_subscribed %(d)s n u) (if b (let d1 (confirmU %(d)s n u) (let d2 (unsubscribe d1 n u) %(r2)s)) %(r1)s))"
            % {"d": db, "r1": rm(db), "r2": rm("d2")})


NL_ARGS = r"(n : nl) -> (u : user) ->"

bench("NLInsert", "NL", "Add a newsletter and user: subscribe u to n via the confirm/subscribe protocol; register the e-mail if u opted in for promotions",
      r"goal : " + NL_ARGS + r""" (d : [nlrecord]) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = true /\
        """ + EMAIL_KEPT % {"v": "v"} + r""" /\
        articles (v, n) = articles (d, n) /\
        """ + OTHERS % {"v": "v"} + "};",
      "(let b (is_subscribed d n u) (if b %s %s))" % (promo_step("d"), sub_flow("d")),
      [("subscribe directly", "(subscribe d n u)"),
       ("skip the promotions/e-mail step", "(let b (is_subscribed d n u) (if b d (let m (is_member d n u) (if m (let a1 (confirmS d n u) (subscribe a1 n u)) (let a0 (insert d n u) (let a1 (confirmS a0 n u) (subscribe a1 n u)))))))"),
       ("always insert", "(let a0 (insert d n u) (let a1 (confirmS a0 n u) (subscribe a1 n u)))")])

bench("NLRemove", "NL", "Remove the (newsletter, user) record: unsubscribe first if needed; clear the e-mail unless u opted in for promotions",
      r"goal : " + NL_ARGS + r""" (d : {v : [nlrecord] | nlmem (v, n, u) = true}) -> {v : [nlrecord] |
        nlmem (v, n, u) = false /\
        """ + EMAIL_CLEARED % {"v": "v"} + r""" /\
        articles (v, n) = articles (d, n) /\
        """ + OTHERS % {"v": "v"} + "};",
      leave_flow("d", lambda x: x),
      [("remove directly", "(remove d n u)"),
       ("unsubscribe only", "(let d1 (confirmU d n u) (unsubscribe d1 n u))"),
       ("always clear the e-mail", "(let b (is_subscribed d n u) (if b (let d1 (confirmU d n u) (let d2 (unsubscribe d1 n u) (let c1 (clear_email d2 u) (remove c1 n u)))) (let c1 (clear_email d u) (remove c1 n u))))")])

bench("NLRRemove", "NL", "Read the article list of n and then remove the subscription of u (Fig. 23)",
      r"goal : " + NL_ARGS + r""" (d : {v : [nlrecord] | nlmem (v, n, u) = true /\ subscribed (v, n, u) = true}) -> {v : rpair |
        \(a : [string]), (s : [nlrecord]). (rfst (v) = a /\ rsnd (v) = s) =>
        (a = articles (d, n) /\ nlmem (s, n, u) = false /\
        """ + EMAIL_CLEARED % {"v": "s"} + r""" /\
        """ + OTHERS % {"v": "s"} + ")};",
      "(let x (read d n u) %s)" % leave_flow("d", lambda y: "(mkres x %s)" % y, subscribed=True),
      [("read after removal", "(let d1 (confirmU d n u) (let d2 (unsubscribe d1 n u) (let p (promotions d2 u) (if p (let r1 (remove d2 n u) (let x (read r1 n u) (mkres x r1))) (let c1 (clear_email d2 u) (let r2 (remove c1 n u) (let x (read r2 n u) (mkres x r2))))))))"),
       ("read only", "(let x (read d n u) (mkres x d))")])

bench("NLInv", "NL", "Subscribe u to n while maintaining the invariant that every user is subscribed to at most one newsletter (unsubscribe u from its current newsletter first)",
      r"goal : " + NL_ARGS + r""" (d : {v : [nlrecord] | """ + INV % {"v": "v"} + r"""}) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = true /\
        """ + INV % {"v": "v"} + r""" /\
        """ + EMAIL_KEPT % {"v": "v"} + r""" /\
        articles (v, n) = articles (d, n) /\
        """ + OTHER_USERS % {"v": "v"} + "};",
      ("(let hs (has_sub d u) (if hs (let n1 (sub_of u d) (let e (eqnl n1 n) (if e %s"
       " (let d1 (confirmU d n1 u) (let d2 (unsubscribe d1 n1 u) %s))))) %s))")
      % (promo_step("d"), sub_flow("d2"), sub_flow("d")),
      [("ignore the invariant (NLInsert)", "(let b (is_subscribed d n u) (if b %s %s))" % (promo_step("d"), sub_flow("d")))])

FW_ARGS = r"""(dt : [int]) -> (sr : {v : [srpair] |
        (\(a : int), (b : int). (central (v, a) = true /\ central (v, b) = true) => a == b) /\
        (\(y : int). central (v, y) = true => device (dt, y) = true)}) ->"""
FW_POST = r""" {v : fwstate |
        \(s : [srpair]), (t : [int]). (fwsr (v) = s /\ fwdt (v) = t) =>
        (%s)};"""
SAME_CENTRALS = r"(\(y : int). central (s, y) = true <=> central (sr, y) = true)"
ADD_DEV = r"(\(y : int). device (t, y) = true <=> (device (dt, y) = true \/ y == x))"


def central_step(S, T):
    return ("(let hc (has_central %(S)s) (if hc (let c (get_central %(S)s) (let s2 (remove_central %(S)s c) (let s3 (mk_central s2 %(T)s x) (mkfw s3 %(T)s))))"
            " (let s3 (mk_central %(S)s %(T)s x) (mkfw s3 %(T)s))))" % {"S": S, "T": T})


def invert_step(S, T):
    return ("(let hc (has_central %(S)s) (if hc (let c (get_central %(S)s) (let s1 (remove_central %(S)s c) (let s2 (invert s1) (let s3 (mk_central s2 %(T)s c) (mkfw s3 %(T)s)))))"
            " (let s2 (invert %(S)s) (mkfw s2 %(T)s))))" % {"S": S, "T": T})


FWINSERT_SOL = "(let b (is_device dt x) (if b (let s1 (add_pair sr dt d x) (mkfw s1 dt)) (let t1 (add_device dt x) (let s1 (add_pair sr t1 d x) (mkfw s1 t1)))))"
bench("FWInsert", "FW", "Insert a normal device x (if not yet present) and allow d to send to x",
      r"goal : " + FW_ARGS + r" (d : {v : int | device (dt, v) = true}) -> (x : int) ->" + FW_POST % (r"""
         device (t, x) = true /\ cansend (s, d, x) = true /\
         """ + ADD_DEV + r""" /\
         """ + SAME_CENTRALS + r""" /\
         (\(a : int), (b : int). cansend (s, a, b) = true <=> (cansend (sr, a, b) = true \/ (a == d /\ b == x)))"""),
      FWINSERT_SOL,
      [("always add the device", "(let t1 (add_device dt x) (let s1 (add_pair sr t1 d x) (mkfw s1 t1)))"),
       ("wrong direction", "(let b (is_device dt x) (if b (let s1 (add_pair sr dt x d) (mkfw s1 dt)) (let t1 (add_device dt x) (let s1 (add_pair sr t1 x d) (mkfw s1 t1)))))"),
       ("connect to all", "(let b (is_device dt x) (if b (let s1 (connect_all sr dt x) (mkfw s1 dt)) (let t1 (add_device dt x) (let s1 (connect_all sr t1 x) (mkfw s1 t1)))))")])

bench("FWMkCentral", "FW", "Insert a device x connected from d and make it the (unique) central device, demoting the current central device if any",
      r"goal : " + FW_ARGS + r" (d : {v : int | device (dt, v) = true}) -> (x : int) ->" + FW_POST % (r"""
         device (t, x) = true /\ cansend (s, d, x) = true /\
         """ + ADD_DEV + r""" /\
         (\(y : int). central (s, y) = true <=> y == x) /\
         (\(a : int), (b : int). cansend (s, a, b) = true <=> (cansend (sr, a, b) = true \/ (a == d /\ b == x)))"""),
      "(let b (is_device dt x) (if b (let s1 (add_pair sr dt d x) %s) (let t1 (add_device dt x) (let s1 (add_pair sr t1 d x) %s))))"
      % (central_step("s1", "dt"), central_step("s1", "t1")),
      [("no central (FWInsert)", FWINSERT_SOL),
       ("make central without demoting", "(let b (is_device dt x) (if b (let s1 (add_pair sr dt d x) (let s3 (mk_central s1 dt x) (mkfw s3 dt))) (let t1 (add_device dt x) (let s1 (add_pair sr t1 d x) (let s3 (mk_central s1 t1 x) (mkfw s3 t1))))))")])

bench("FWInsCons", "FW", "Insert a device x (if not yet present) connected in both directions to every device",
      r"goal : " + FW_ARGS + r" (x : int) ->" + FW_POST % (r"""
         device (t, x) = true /\
         """ + ADD_DEV + r""" /\
         """ + SAME_CENTRALS + r""" /\
         (\(y : int). device (dt, y) = true => (cansend (s, x, y) = true /\ cansend (s, y, x) = true)) /\
         (\(a : int), (b : int). cansend (s, a, b) = true <=> (cansend (sr, a, b) = true \/ (a == x /\ device (t, b) = true) \/ (device (t, a) = true /\ b == x)))"""),
      "(let b (is_device dt x) (if b (let s1 (connect_all sr dt x) (mkfw s1 dt)) (let t1 (add_device dt x) (let s1 (connect_all sr t1 x) (mkfw s1 t1)))))",
      [("connect over the old device table", "(let t1 (add_device dt x) (let s1 (connect_all sr dt x) (mkfw s1 t1)))"),
       ("add the device only", "(let b (is_device dt x) (if b (mkfw sr dt) (let t1 (add_device dt x) (mkfw sr t1))))")])

bench("FWInvert", "FW", "Invert all connections; inversion requires that no device is central, so the central device is demoted and restored",
      r"goal : " + FW_ARGS + FW_POST % (r"""
         t = dt /\
         """ + SAME_CENTRALS + r""" /\
         (\(a : int), (b : int). cansend (s, a, b) = true <=> cansend (sr, b, a) = true)"""),
      invert_step("sr", "dt"),
      [("identity", "(mkfw sr dt)"),
       ("invert directly", "(let s2 (invert sr) (mkfw s2 dt))"),
       ("forget to restore the central", "(let hc (has_central sr) (if hc (let c (get_central sr) (let s1 (remove_central sr c) (let s2 (invert s1) (mkfw s2 dt)))) (let s2 (invert sr) (mkfw s2 dt))))")])

bench("FWInvertDel", "FW", "Delete the (non-central) device d with all its connections, and invert the remaining connections",
      r"goal : " + FW_ARGS + r" (d : {v : int | device (dt, v) = true /\ central (sr, v) = false}) ->" + FW_POST % (r"""
         (\(y : int). device (t, y) = true <=> (device (dt, y) = true /\ not (y == d))) /\
         """ + SAME_CENTRALS + r""" /\
         (\(a : int), (b : int). cansend (s, a, b) = true <=> (cansend (sr, b, a) = true /\ not (a == d) /\ not (b == d)))"""),
      "(let s0 (disconnect sr d) (let t1 (del_device s0 dt d) %s))" % invert_step("s0", "t1"),
      [("invert only (FWInvert)", invert_step("sr", "dt")),
       ("delete without disconnecting", "(let t1 (del_device sr dt d) (mkfw sr t1))"),
       ("disconnect but keep the device", "(let s0 (disconnect sr d) %s)" % invert_step("s0", "dt"))])
