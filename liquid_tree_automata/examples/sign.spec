zero : {v : int | v == 0};
one : {v : int | v == 1};
mone : {v : int | v + 1 == 0};
gt : (x : int) -> (y : int) -> {v : bool | [v = true] <=> x > y};

goal : (x : int) -> {v : int | (x > 0 => v == 1) /\ (x == 0 => v == 0) /\ (0 > x => v + 1 == 0)};
