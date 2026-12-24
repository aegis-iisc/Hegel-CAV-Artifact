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

length : (l : [int]) -> {v : int | v == llen (l)};

null : (l : [int]) -> {v : bool | [v = true] <=> llen (l) == 0};

cons : (x : int) -> (l : [int]) -> {v : [int] | llen (v) == llen (l) + 1 /\
        (\(i : int). i == 0 => nth (v, i) == x) /\
        (\(i : int), (j : int). (llen (l) > i /\ not (0 > i) /\ j == i + 1) => nth (v, j) == nth (l, i))};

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

splitAt : (n : {v : int | not (0 > v)}) -> (l : {v : [int] | not (n > llen (v))}) -> {v : plist |
        \(a : [int]), (b : [int]). (fst (v) = a /\ snd (v) = b) =>
            (llen (a) == n /\ llen (a) + llen (b) == llen (l) /\
            (\(i : int). (llen (a) > i /\ not (0 > i)) => nth (a, i) == nth (l, i)) /\
            (\(i : int), (j : int). (llen (b) > i /\ not (0 > i) /\ j == i + n) => nth (b, i) == nth (l, j)))};

(p) map : (f : (x : int) -> {v : int | p (x, v) = true}) -> (l : [int]) -> {v : [int] | llen (v) == llen (l) /\
        (\(i : int), (a : int), (b : int). (llen (l) > i /\ not (0 > i) /\ a == nth (l, i) /\ b == nth (v, i)) => p (a, b) = true) /\
        (\(u : int). lmem (v, u) = true => (exists (w : int). lmem (l, w) = true /\ p (w, u) = true)) /\
        (\(w : int). lmem (l, w) = true => (exists (u : int). lmem (v, u) = true /\ p (w, u) = true))};

(r) filter : (h : (x : int) -> {v : bool | r (x, v) = true}) -> (l : [int]) -> {v : [int] | not (llen (v) > llen (l)) /\
        (\(u : int), (t : bool). (lmem (v, u) = true /\ [t = true]) => (lmem (l, u) = true /\ r (u, t) = true)) /\
        (\(u : int), (t : bool). (lmem (l, u) = true /\ lmem (v, u) = false /\ [t = false]) => r (u, t) = true)};

zip : (l1 : [int]) -> (l2 : {v : [int] | llen (v) == llen (l1)}) -> {v : [ipair] | plen (v) == llen (l1) /\
        (\(i : int), (e : ipair). (llen (l1) > i /\ not (0 > i) /\ e = pnth (v, i)) => (ppr1 (e) == nth (l1, i) /\ ppr2 (e) == nth (l2, i)))};

goal : (pr : (x : int) -> {v : bool | [v = true] <=> papp (x) = true}) -> (f : (x : int) -> {v : int | v == fapp (x)}) -> (g : (x : int) -> {v : int | v == gapp (x)}) -> (xs : [int]) ->
    {v : [int] | not (llen (v) > llen (xs)) /\
        (\(u : int). lmem (v, u) = true <=> (exists (w : int), (y : int), (t : int), (s : int). lmem (xs, w) = true /\ y == fapp (w) /\ t == gapp (y) /\ papp (t) = true /\ s == fapp (t) /\ u == gapp (s)))};
