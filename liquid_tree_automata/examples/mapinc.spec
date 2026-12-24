qualifier llen : [int] :-> int;
qualifier nth : [int] :-> int :-> int;

inc : (x : int) -> {v : int | v == x + 1};
(p) map : (f : (x : int) -> {v : int | p (x, v) = true}) -> (l : [int]) -> {v : [int] | llen (v) == llen (l) /\
        (\(i : int), (a : int), (b : int). (llen (l) > i /\ not (0 > i) /\ a == nth (l, i) /\ b == nth (v, i)) => p (a, b) = true)};

goal : (l : [int]) -> {v : [int] | llen (v) == llen (l) /\
        (\(i : int). (llen (l) > i /\ not (0 > i)) => nth (v, i) == nth (l, i) + 1)};
