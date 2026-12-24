type nl;
type user;
type nlrecord;
type rpair;
type srpair;
type fwstate;

qualifier nlmem : [nlrecord] :-> nl :-> user :-> bool;
qualifier subscribed : [nlrecord] :-> nl :-> user :-> bool;
qualifier cs : [nlrecord] :-> nl :-> user :-> bool;
qualifier cu : [nlrecord] :-> nl :-> user :-> bool;
qualifier promo : [nlrecord] :-> user :-> bool;
qualifier email : [nlrecord] :-> user :-> bool;
qualifier articles : [nlrecord] :-> nl :-> [string];
qualifier rfst : rpair :-> [string];
qualifier rsnd : rpair :-> [nlrecord];

qualifier device : [int] :-> int :-> bool;
qualifier cansend : [srpair] :-> int :-> int :-> bool;
qualifier central : [srpair] :-> int :-> bool;
qualifier fwsr : fwstate :-> [srpair];
qualifier fwdt : fwstate :-> [int];

is_member : (d : [nlrecord]) -> (n : nl) -> (u : user) -> {v : bool | [v = true] <=> nlmem (d, n, u) = true};

is_subscribed : (d : [nlrecord]) -> (n : nl) -> (u : user) -> {v : bool |
        ([v = true] <=> subscribed (d, n, u) = true) /\ ([v = true] => nlmem (d, n, u) = true)};

promotions : (d : [nlrecord]) -> (u : user) -> {v : bool | [v = true] <=> promo (d, u) = true};

has_sub : (d : [nlrecord]) -> (u : user) -> {v : bool | [v = true] <=> (exists (n2 : nl). subscribed (d, n2, u) = true)};

sub_of : (u : user) -> (d : {v : [nlrecord] | exists (n2 : nl). subscribed (v, n2, u) = true}) -> {v : nl | subscribed (d, v, u) = true /\ nlmem (d, v, u) = true};

eqnl : (a : nl) -> (b : nl) -> {v : bool | [v = true] <=> [a = b]};

insert : (d : [nlrecord]) -> (n : nl) -> (u : {v : user | nlmem (d, n, v) = false}) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = false /\ cs (v, n, u) = false /\ cu (v, n, u) = false /\
        (\(n2 : nl), (u2 : user). (not ([n2 = n] /\ [u2 = u])) => ((nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true))) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ (email (v, u2) = true <=> email (d, u2) = true)) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

confirmS : (d : [nlrecord]) -> (n : nl) -> (u : {v : user | nlmem (d, n, v) = true /\ subscribed (d, n, v) = false}) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = false /\ cs (v, n, u) = true /\
        (\(n2 : nl), (u2 : user). (not ([n2 = n] /\ [u2 = u])) => ((nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true))) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ (email (v, u2) = true <=> email (d, u2) = true)) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

subscribe : (d : [nlrecord]) -> (n : nl) -> (u : {v : user | nlmem (d, n, v) = true /\ cs (d, n, v) = true}) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = true /\ cs (v, n, u) = false /\
        (\(n2 : nl), (u2 : user). (not ([n2 = n] /\ [u2 = u])) => ((nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true))) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ (email (v, u2) = true <=> email (d, u2) = true)) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

confirmU : (d : [nlrecord]) -> (n : nl) -> (u : {v : user | nlmem (d, n, v) = true /\ subscribed (d, n, v) = true}) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = true /\ cu (v, n, u) = true /\
        (\(n2 : nl), (u2 : user). (not ([n2 = n] /\ [u2 = u])) => ((nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true))) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ (email (v, u2) = true <=> email (d, u2) = true)) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

unsubscribe : (d : [nlrecord]) -> (n : nl) -> (u : {v : user | nlmem (d, n, v) = true /\ cu (d, n, v) = true}) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = false /\ cu (v, n, u) = false /\
        (\(n2 : nl), (u2 : user). (not ([n2 = n] /\ [u2 = u])) => ((nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true))) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ (email (v, u2) = true <=> email (d, u2) = true)) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

remove : (d : [nlrecord]) -> (n : nl) -> (u : {v : user | nlmem (d, n, v) = true /\ subscribed (d, n, v) = false /\ (promo (d, v) = false => email (d, v) = false)}) -> {v : [nlrecord] |
        nlmem (v, n, u) = false /\ subscribed (v, n, u) = false /\
        (\(n2 : nl), (u2 : user). (not ([n2 = n] /\ [u2 = u])) => ((nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true))) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ (email (v, u2) = true <=> email (d, u2) = true)) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

add_email : (d : [nlrecord]) -> (u : {v : user | promo (d, v) = true}) -> {v : [nlrecord] |
        email (v, u) = true /\
        (\(n2 : nl), (u2 : user). (nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true) /\
                                  (cs (v, n2, u2) = true <=> cs (d, n2, u2) = true) /\ (cu (v, n2, u2) = true <=> cu (d, n2, u2) = true)) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ ((not [u2 = u]) => (email (v, u2) = true <=> email (d, u2) = true))) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

clear_email : (d : [nlrecord]) -> (u : {v : user | promo (d, v) = false}) -> {v : [nlrecord] |
        email (v, u) = false /\
        (\(n2 : nl), (u2 : user). (nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true) /\
                                  (cs (v, n2, u2) = true <=> cs (d, n2, u2) = true) /\ (cu (v, n2, u2) = true <=> cu (d, n2, u2) = true)) /\
        (\(u2 : user). (promo (v, u2) = true <=> promo (d, u2) = true) /\ ((not [u2 = u]) => (email (v, u2) = true <=> email (d, u2) = true))) /\
        (\(n2 : nl). articles (v, n2) = articles (d, n2))};

read : (d : [nlrecord]) -> (n : nl) -> (u : {v : user | nlmem (d, n, v) = true /\ subscribed (d, n, v) = true}) -> {v : [string] | v = articles (d, n)};

mkres : (a : [string]) -> (d : [nlrecord]) -> {v : rpair | rfst (v) = a /\ rsnd (v) = d};

is_device : (dt : [int]) -> (x : int) -> {v : bool | [v = true] <=> device (dt, x) = true};

is_central : (sr : [srpair]) -> (x : int) -> {v : bool | [v = true] <=> central (sr, x) = true};

has_central : (sr : [srpair]) -> {v : bool | [v = true] <=> (exists (y : int). central (sr, y) = true)};

get_central : (sr : {v : [srpair] | exists (y : int). central (v, y) = true}) -> {v : int | central (sr, v) = true};

eqd : (a : int) -> (b : int) -> {v : bool | [v = true] <=> a == b};

add_device : (dt : [int]) -> (x : {v : int | device (dt, v) = false}) -> {v : [int] |
        \(y : int). device (v, y) = true <=> (device (dt, y) = true \/ y == x)};

del_device : (sr : [srpair]) -> (dt : [int]) -> (x : {v : int | device (dt, v) = true /\ central (sr, v) = false /\
                                                   (\(y : int). cansend (sr, v, y) = false /\ cansend (sr, y, v) = false)}) -> {v : [int] |
        \(y : int). device (v, y) = true <=> (device (dt, y) = true /\ not (y == x))};

disconnect : (sr : [srpair]) -> (x : int) -> {v : [srpair] |
        (\(y : int). cansend (v, x, y) = false /\ cansend (v, y, x) = false) /\
        (\(a : int), (b : int). (not (a == x) /\ not (b == x)) => (cansend (v, a, b) = true <=> cansend (sr, a, b) = true)) /\
        (\(y : int). central (v, y) = true <=> central (sr, y) = true)};

add_pair : (sr : [srpair]) -> (dt : [int]) -> (a : {v : int | device (dt, v) = true}) -> (b : {v : int | device (dt, v) = true}) -> {v : [srpair] |
        (\(p : int), (q : int). cansend (v, p, q) = true <=> (cansend (sr, p, q) = true \/ (p == a /\ q == b))) /\
        (\(y : int). central (v, y) = true <=> central (sr, y) = true)};

connect_all : (sr : [srpair]) -> (dt : [int]) -> (x : {v : int | device (dt, v) = true}) -> {v : [srpair] |
        (\(p : int), (q : int). cansend (v, p, q) = true <=> (cansend (sr, p, q) = true \/ (p == x /\ device (dt, q) = true) \/ (device (dt, p) = true /\ q == x))) /\
        (\(y : int). central (v, y) = true <=> central (sr, y) = true)};

mk_central : (sr : {v : [srpair] | \(y : int). central (v, y) = false}) -> (dt : [int]) -> (x : {v : int | device (dt, v) = true}) -> {v : [srpair] |
        (\(y : int). central (v, y) = true <=> y == x) /\
        (\(p : int), (q : int). cansend (v, p, q) = true <=> cansend (sr, p, q) = true)};

remove_central : (sr : [srpair]) -> (x : {v : int | central (sr, v) = true}) -> {v : [srpair] |
        (\(y : int). central (v, y) = true <=> (central (sr, y) = true /\ not (y == x))) /\
        (\(p : int), (q : int). cansend (v, p, q) = true <=> cansend (sr, p, q) = true)};

invert : (sr : {v : [srpair] | \(y : int). central (v, y) = false}) -> {v : [srpair] |
        (\(p : int), (q : int). cansend (v, p, q) = true <=> cansend (sr, q, p) = true) /\
        (\(y : int). central (v, y) = true <=> central (sr, y) = true)};

mkfw : (sr : [srpair]) -> (dt : [int]) -> {v : fwstate | fwsr (v) = sr /\ fwdt (v) = dt};

goal : (n : nl) -> (u : user) -> (d : {v : [nlrecord] | (\(n1 : nl), (n2 : nl), (u2 : user). (subscribed (v, n1, u2) = true /\ subscribed (v, n2, u2) = true) => [n1 = n2])}) -> {v : [nlrecord] |
        nlmem (v, n, u) = true /\ subscribed (v, n, u) = true /\
        (\(n1 : nl), (n2 : nl), (u2 : user). (subscribed (v, n1, u2) = true /\ subscribed (v, n2, u2) = true) => [n1 = n2]) /\
        (promo (v, u) = true <=> promo (d, u) = true) /\
        (promo (v, u) = true => email (v, u) = true) /\
        (promo (v, u) = false => (email (v, u) = true <=> email (d, u) = true)) /\
        articles (v, n) = articles (d, n) /\
        (\(n2 : nl), (u2 : user). (not [u2 = u]) =>
            ((nlmem (v, n2, u2) = true <=> nlmem (d, n2, u2) = true) /\ (subscribed (v, n2, u2) = true <=> subscribed (d, n2, u2) = true)))};
