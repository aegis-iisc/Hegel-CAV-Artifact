qualifier llen : [int] :-> int;
qualifier nth : [int] :-> int :-> int;

null : (l : [int]) -> {v : bool | [v = true] <=> llen (l) == 0};
hd : (l : {v : [int] | llen (v) > 0}) -> {v : int | \(i : int). i == 0 => v == nth (l, i)};
zero : {v : int | v == 0};

goal : (d : int) -> (l : {v : [int] | not (0 > llen (v))}) -> {v : int | (llen (l) == 0 => v == d) /\
        (llen (l) > 0 => (\(i : int). i == 0 => v == nth (l, i)))};
