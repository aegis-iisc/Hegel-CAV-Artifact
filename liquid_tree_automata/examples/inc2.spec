zero : {v : int | v == 0};
inc : (x : int) -> {v : int | v == x + 1};
dec : (x : int) -> {v : int | v + 1 == x};
plus : (x : int) -> (y : int) -> {v : int | v == x + y};

goal : (n : int) -> {v : int | v == n + 2};
