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

singleton : (x : int) -> {v : [int] | llen (v) == 1 /\
        (\(i : int). i == 0 => nth (v, i) == x)};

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

zip : (l1 : [int]) -> (l2 : {v : [int] | llen (v) == llen (l1)}) -> {v : [ipair] | plen (v) == llen (l1) /\
        (\(i : int), (e : ipair). (llen (l1) > i /\ not (0 > i) /\ e = pnth (v, i)) => (ppr1 (e) == nth (l1, i) /\ ppr2 (e) == nth (l2, i)))};

fhead : (fl : {v : [fn] | fnlen (v) > 0}) -> {v : fn | \(i : int). i == 0 => v = fnth (fl, i)};

flast : (fl : {v : [fn] | fnlen (v) > 0}) -> {v : fn | \(i : int). i + 1 == fnlen (fl) => v = fnth (fl, i)};

fapply : (h : fn) -> (x : int) -> {v : int | v == apply (h, x)};

ap : (fl : [fn]) -> (xs : {v : [int] | llen (v) == 1}) -> {v : [int] | llen (v) == fnlen (fl) /\
        (\(i : int), (j : int), (y : int), (h : fn). (fnlen (fl) > i /\ not (0 > i) /\ j == 0 /\ y == nth (xs, j) /\ h = fnth (fl, i)) => nth (v, i) == apply (h, y))};

goal : (fl : {v : [fn] | fnlen (v) > 0}) -> (s : int) ->
    {v : [int] | llen (v) == 1 /\
        (\(i : int), (j : int), (h : fn). (i + 1 == fnlen (fl) /\ j == 0 /\ h = fnth (fl, i)) => nth (v, j) == apply (h, s))};
