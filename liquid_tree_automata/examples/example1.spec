qualifier llen : [int] :-> int;
qualifier nth : [int] :-> int :-> int;

nonneg : {v : int | not (0 > v)};
anyint : {v : int | true};
replicate : (n : {v : int | not (0 > v)}) -> (x : int) -> {v : [int] | llen (v) == n /\
        (\(i : int). (llen (v) > i /\ not (0 > i)) => nth (v, i) == x)};

goal : (z : int) -> {v : [int] | not (0 > llen (v)) /\
        (\(i : int). (llen (v) > i /\ not (0 > i)) => nth (v, i) == z)};
