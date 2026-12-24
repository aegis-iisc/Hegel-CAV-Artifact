qualifier llen : [int] :-> int;
qualifier nth : [int] :-> int :-> int;

snoc : (l : [int]) -> (x : int) -> {v : [int] | llen (v) == llen (l) + 1 /\
        (\(i : int). i == llen (l) => nth (v, i) == x) /\
        (\(i : int). (llen (l) > i /\ not (0 > i)) => nth (v, i) == nth (l, i))};
index : (l : [int]) -> (n : {v : int | llen (l) > v /\ not (0 > v)}) -> {v : int | v == nth (l, n)};
inc : (x : int) -> {v : int | v == x + 1};

goal : (x : int) -> (z : {v : [int] | llen (v) > x /\ not (0 > x)}) ->
    {v : [int] | llen (v) == llen (z) + 1 /\
        (\(i : int). (llen (z) > i /\ not (0 > i)) => nth (v, i) == nth (z, i)) /\
        (\(k : int). k == llen (z) => nth (v, k) == nth (z, x))};
