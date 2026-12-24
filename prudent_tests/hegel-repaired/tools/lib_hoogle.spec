type ipair;
type plist;
type spair;
type fn;

qualifier llen : [int] :-> int;
qualifier nth : [int] :-> int :-> int;
qualifier lmem : [int] :-> int :-> bool;

qualifier ppr1 : ipair :-> int;
qualifier ppr2 : ipair :-> int;
qualifier plen : [ipair] :-> int;
qualifier pnth : [ipair] :-> int :-> ipair;
qualifier haskey : [ipair] :-> int :-> bool;
qualifier hasval : [ipair] :-> int :-> bool;
qualifier valof : [ipair] :-> int :-> int;
qualifier keyof : [ipair] :-> int :-> int;

qualifier fst : plist :-> [int];
qualifier snd : plist :-> [int];

qualifier slen : string :-> int;
qualifier snth : string :-> int :-> char;
qualifier smem : string :-> char :-> bool;
qualifier sidx : string :-> char :-> int;
qualifier sfst : spair :-> string;
qualifier ssnd : spair :-> string;

qualifier fnlen : [fn] :-> int;
qualifier fnth : [fn] :-> int :-> fn;
qualifier apply : fn :-> int :-> int;

qualifier fapp : int :-> int;
qualifier gapp : int :-> int;
qualifier papp : int :-> bool;
qualifier fiter : int :-> int :-> int;

qualifier p : int :-> int :-> bool;
qualifier q : int :-> int :-> bool;
qualifier r : int :-> bool :-> bool;

zero : {v : int | v == 0};

inc : (x : int) -> {v : int | v == x + 1};

dec : (x : int) -> {v : int | v + 1 == x};

plus : (x : int) -> (y : int) -> {v : int | v == x + y};

minus : (x : int) -> (y : int) -> {v : int | v + y == x};

eqi : (x : int) -> (y : int) -> {v : bool | [v = true] <=> x == y};

notb : (a : bool) -> {v : bool | [v = true] <=> [a = false]};

andb : (a : bool) -> (b : bool) -> {v : bool | [v = true] <=> ([a = true] /\ [b = true])};

orb : (a : bool) -> (b : bool) -> {v : bool | [v = true] <=> ([a = true] \/ [b = true])};

nil : {v : [int] | llen (v) == 0};

length : (l : [int]) -> {v : int | v == llen (l)};

null : (l : [int]) -> {v : bool | [v = true] <=> llen (l) == 0};

elem : (x : int) -> (l : [int]) -> {v : bool | [v = true] <=> lmem (l, x) = true};

singleton : (x : int) -> {v : [int] | llen (v) == 1 /\
        (\(i : int). i == 0 => nth (v, i) == x)};

cons : (x : int) -> (l : [int]) -> {v : [int] | llen (v) == llen (l) + 1 /\
        (\(i : int). i == 0 => nth (v, i) == x) /\
        (\(i : int), (j : int). (llen (l) > i /\ not (0 > i) /\ j == i + 1) => nth (v, j) == nth (l, i))};

snoc : (l : [int]) -> (x : int) -> {v : [int] | llen (v) == llen (l) + 1 /\
        (\(i : int). i == llen (l) => nth (v, i) == x) /\
        (\(i : int). (llen (l) > i /\ not (0 > i)) => nth (v, i) == nth (l, i))};

append : (l1 : [int]) -> (l2 : [int]) -> {v : [int] | llen (v) == llen (l1) + llen (l2) /\
        (\(i : int). (llen (l1) > i /\ not (0 > i)) => nth (v, i) == nth (l1, i)) /\
        (\(i : int), (j : int). (llen (l2) > i /\ not (0 > i) /\ j == i + llen (l1)) => nth (v, j) == nth (l2, i))};

rev : (l : [int]) -> {v : [int] | llen (v) == llen (l) /\
        (\(i : int), (j : int). (llen (l) > i /\ not (0 > i) /\ i + j + 1 == llen (l)) => nth (v, i) == nth (l, j))};

hd : (l : {v : [int] | llen (v) > 0}) -> {v : int | \(i : int). i == 0 => v == nth (l, i)};

last : (l : {v : [int] | llen (v) > 0}) -> {v : int | \(i : int). i + 1 == llen (l) => v == nth (l, i)};

tl : (l : {v : [int] | llen (v) > 0}) -> {v : [int] | llen (v) + 1 == llen (l) /\
        (\(i : int), (j : int). (llen (v) > i /\ not (0 > i) /\ j == i + 1) => nth (v, i) == nth (l, j))};

init : (l : {v : [int] | llen (v) > 0}) -> {v : [int] | llen (v) + 1 == llen (l) /\
        (\(i : int). (llen (v) > i /\ not (0 > i)) => nth (v, i) == nth (l, i))};

index : (l : [int]) -> (n : {v : int | llen (l) > v /\ not (0 > v)}) -> {v : int | v == nth (l, n)};

take : (n : {v : int | not (0 > v)}) -> (l : {v : [int] | not (n > llen (v))}) -> {v : [int] | llen (v) == n /\
        (\(i : int). (llen (v) > i /\ not (0 > i)) => nth (v, i) == nth (l, i))};

drop : (n : {v : int | not (0 > v)}) -> (l : {v : [int] | not (n > llen (v))}) -> {v : [int] | llen (v) + n == llen (l) /\
        (\(i : int), (j : int). (llen (v) > i /\ not (0 > i) /\ j == i + n) => nth (v, i) == nth (l, j))};

replicate : (n : {v : int | not (0 > v)}) -> (x : int) -> {v : [int] | llen (v) == n /\
        (\(i : int). (llen (v) > i /\ not (0 > i)) => nth (v, i) == x)};

splitAt : (n : {v : int | not (0 > v)}) -> (l : {v : [int] | not (n > llen (v))}) -> {v : plist |
        \(a : [int]), (b : [int]). (fst (v) = a /\ snd (v) = b) =>
            (llen (a) == n /\ llen (a) + llen (b) == llen (l) /\
            (\(i : int). (llen (a) > i /\ not (0 > i)) => nth (a, i) == nth (l, i)) /\
            (\(i : int), (j : int). (llen (b) > i /\ not (0 > i) /\ j == i + n) => nth (b, i) == nth (l, j)))};

fst : (x : plist) -> {v : [int] | v = fst (x)};

snd : (x : plist) -> {v : [int] | v = snd (x)};

mkpair : (a : [int]) -> (b : [int]) -> {v : plist | fst (v) = a /\ snd (v) = b};

swap : (x : plist) -> {v : plist | fst (v) = snd (x) /\ snd (v) = fst (x)};

(p) map : (f : (x : int) -> {v : int | p (x, v) = true}) -> (l : [int]) -> {v : [int] | llen (v) == llen (l) /\
        (\(i : int), (a : int), (b : int). (llen (l) > i /\ not (0 > i) /\ a == nth (l, i) /\ b == nth (v, i)) => p (a, b) = true) /\
        (\(u : int). lmem (v, u) = true => (exists (w : int). lmem (l, w) = true /\ p (w, u) = true)) /\
        (\(w : int). lmem (l, w) = true => (exists (u : int). lmem (v, u) = true /\ p (w, u) = true))};

(r) filter : (h : (x : int) -> {v : bool | r (x, v) = true}) -> (l : [int]) -> {v : [int] | not (llen (v) > llen (l)) /\
        (\(u : int), (t : bool). (lmem (v, u) = true /\ [t = true]) => (lmem (l, u) = true /\ r (u, t) = true)) /\
        (\(u : int), (t : bool). (lmem (l, u) = true /\ lmem (v, u) = false /\ [t = false]) => r (u, t) = true)};

(p, q) compose : (f : (x : int) -> {v : int | p (x, v) = true}) -> (g : (y : int) -> {v : int | q (y, v) = true}) -> (z : int) ->
        {v : int | exists (m : int). q (z, m) = true /\ p (m, v) = true};

applyN : (f : (x : int) -> {v : int | v == fapp (x)}) -> (n : {v : int | not (0 > v)}) -> (x : int) -> {v : int | v == fiter (n, x)};

pfst : (e : ipair) -> {v : int | v == ppr1 (e)};

psnd : (e : ipair) -> {v : int | v == ppr2 (e)};

mkipair : (a : int) -> (b : int) -> {v : ipair | ppr1 (v) == a /\ ppr2 (v) == b};

plength : (l : [ipair]) -> {v : int | v == plen (l)};

phd : (l : {v : [ipair] | plen (v) > 0}) -> {v : ipair | \(i : int). i == 0 => v = pnth (l, i)};

plast : (l : {v : [ipair] | plen (v) > 0}) -> {v : ipair | \(i : int). i + 1 == plen (l) => v = pnth (l, i)};

zip : (l1 : [int]) -> (l2 : {v : [int] | llen (v) == llen (l1)}) -> {v : [ipair] | plen (v) == llen (l1) /\
        (\(i : int), (e : ipair). (llen (l1) > i /\ not (0 > i) /\ e = pnth (v, i)) => (ppr1 (e) == nth (l1, i) /\ ppr2 (e) == nth (l2, i)))};

prev : (l : [ipair]) -> {v : [ipair] | plen (v) == plen (l) /\
        (\(i : int), (j : int). (plen (l) > i /\ not (0 > i) /\ i + j + 1 == plen (l)) => pnth (v, i) = pnth (l, j))};

swapall : (l : [ipair]) -> {v : [ipair] | plen (v) == plen (l) /\
        (\(i : int), (a : ipair), (b : ipair). (plen (l) > i /\ not (0 > i) /\ a = pnth (l, i) /\ b = pnth (v, i)) => (ppr1 (b) == ppr2 (a) /\ ppr2 (b) == ppr1 (a))) /\
        (\(u : int). (haskey (v, u) = true <=> hasval (l, u) = true) /\ (hasval (v, u) = true <=> haskey (l, u) = true) /\
                     valof (v, u) == keyof (l, u) /\ keyof (v, u) == valof (l, u))};

hasKey : (k : int) -> (l : [ipair]) -> {v : bool | [v = true] <=> haskey (l, k) = true};

lookup : (k : int) -> (l : {v : [ipair] | haskey (v, k) = true}) -> {v : int | v == valof (l, k)};

slength : (s : string) -> {v : int | v == slen (s)};

selem : (c : char) -> (s : string) -> {v : bool | [v = true] <=> smem (s, c) = true};

sindex : (s : string) -> (c : {v : char | smem (s, v) = true}) -> {v : int | v == sidx (s, c) /\ slen (s) > v /\ not (0 > v)};

stake : (n : {v : int | not (0 > v)}) -> (s : {v : string | not (n > slen (v))}) -> {v : string | slen (v) == n /\
        (\(i : int). (slen (v) > i /\ not (0 > i)) => snth (v, i) = snth (s, i))};

sdrop : (n : {v : int | not (0 > v)}) -> (s : {v : string | not (n > slen (v))}) -> {v : string | slen (v) + n == slen (s) /\
        (\(i : int), (j : int). (slen (v) > i /\ not (0 > i) /\ j == i + n) => snth (v, i) = snth (s, j))};

scons : (c : char) -> (s : string) -> {v : string | slen (v) == slen (s) + 1 /\
        (\(i : int). i == 0 => snth (v, i) = c) /\
        (\(i : int), (j : int). (slen (s) > i /\ not (0 > i) /\ j == i + 1) => snth (v, j) = snth (s, i))};

ssnoc : (s : string) -> (c : char) -> {v : string | slen (v) == slen (s) + 1 /\
        (\(i : int). i == slen (s) => snth (v, i) = c) /\
        (\(i : int). (slen (s) > i /\ not (0 > i)) => snth (v, i) = snth (s, i))};

sreverse : (s : string) -> {v : string | slen (v) == slen (s) /\
        (\(i : int), (j : int). (slen (s) > i /\ not (0 > i) /\ i + j + 1 == slen (s)) => snth (v, i) = snth (s, j))};

mkspair : (a : string) -> (b : string) -> {v : spair | sfst (v) = a /\ ssnd (v) = b};

sswap : (x : spair) -> {v : spair | sfst (v) = ssnd (x) /\ ssnd (v) = sfst (x)};

sfst : (x : spair) -> {v : string | v = sfst (x)};

ssnd : (x : spair) -> {v : string | v = ssnd (x)};

fnlength : (fl : [fn]) -> {v : int | v == fnlen (fl)};

fhead : (fl : {v : [fn] | fnlen (v) > 0}) -> {v : fn | \(i : int). i == 0 => v = fnth (fl, i)};

flast : (fl : {v : [fn] | fnlen (v) > 0}) -> {v : fn | \(i : int). i + 1 == fnlen (fl) => v = fnth (fl, i)};

fapply : (h : fn) -> (x : int) -> {v : int | v == apply (h, x)};

ap : (fl : [fn]) -> (xs : {v : [int] | llen (v) == 1}) -> {v : [int] | llen (v) == fnlen (fl) /\
        (\(i : int), (j : int), (y : int), (h : fn). (fnlen (fl) > i /\ not (0 > i) /\ j == 0 /\ y == nth (xs, j) /\ h = fnth (fl, i)) => nth (v, i) == apply (h, y))};
