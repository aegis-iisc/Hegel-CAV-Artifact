gt : (x : int) -> (y : int) -> {v : bool | [v = true] <=> x > y};
inc : (x : int) -> {v : int | v == x + 1};

goal : (a : int) -> (b : int) -> {v : int | not (a > v) /\ not (b > v) /\ (v == a \/ v == b)};
