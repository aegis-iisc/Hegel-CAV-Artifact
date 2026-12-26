# RQ1 (Hoogle+ suite of hegel-repaired): effect of Similarity, before and after element probes (A)

Setup:
- 42 benchmarks; k = 5; timeout 300 s; z3 with MBQI off; 4 runs in parallel on a 12-core machine.
- "sim" is the default configuration; "nosim" adds `-nosim`.
- Every returned solution was checked independently by `prudent_tests/hegel-repaired/tools`: 20 random concrete tests plus z3 verification conditions over the library specs. ✓ means it passed both.
- base = commit 01a475e: goal-directed measure abstraction.
- A = base plus element probes in the abstraction, similarity candidates indexed by abstract value, and similarity only for informative terms.

Summary (8 benchmarks solved by both configurations and taking ≥ 1 s):

| | with Similarity | -nosim | states with / without |
|---|---|---|---|
| base | 211.6 s | 289.0 s | 454k / 850k |
| A | 127.3 s | 105.4 s | 407k / 808k |

SMT queries on nth2:

| | similarity | goal checks | prune |
|---|---|---|---|
| base, sim | 251.6k (96 s, 10% merge) | 23.6k (28 s) | 27.5k (12 s) |
| base, nosim | – | 61.6k (73 s) | 44.2k (19 s) |
| A, sim | 78.9k (66 s, 43% merge) | 698 (1 s) | 23.3k (9 s) |
| A, nosim | – | 891 (1 s) | 42.9k (17 s) |

## base (commit 01a475e): with Similarity vs -nosim

T in seconds (TO(n) = timeout at 300 s after size n), #SMT = SMT queries, |Q| = states created, merged = transitions merged by Similarity.

| Benchmark | calls | T sim | T nosim | #SMT sim | #SMT nosim | \|Q\| sim | \|Q\| nosim | merged | sol. |
|---|---|---|---|---|---|---|---|---|---|
| nth1 | 4 | 12.2 | 14.5 | 20.6k | 9.5k | 61.5k | 108.9k | 1068 | ✓ |
| nth2 | 5 | 184.9 | 260.6 | 305.3k | 108.0k | 307.5k | 561.4k | 12813 | ✓ |
| nth3 | 6 | TO(4) | TO(4) | 315.6k | 118.6k | 355.6k | 593.1k | 12813 |  |
| revAppend1 | 2 | 0.0 | 0.0 | 11 | 10 | 221 | 221 | 0 | ✓ |
| revAppend2 | 2 | 0.0 | 0.0 | 14 | 13 | 251 | 251 | 0 | ✓ |
| revAppend3 | 3 | 0.0 | 0.0 | 13 | 12 | 248 | 248 | 0 | ✓ |
| revZip1 | 2 | 0.0 | 0.0 | 92 | 83 | 878 | 878 | 0 | ✓ |
| revZip2 | 2 | 0.0 | 0.0 | 64 | 53 | 752 | 752 | 0 | ✓ |
| revZip3 | 2 | 0.1 | 0.1 | 100 | 91 | 902 | 902 | 0 | ✓ |
| splitAt1 | 5 | 1.4 | 1.7 | 2.5k | 2.7k | 15.3k | 26.5k | 62 | ✓ |
| splitAt2 | 5 | 1.3 | 1.4 | 2.3k | 2.3k | 14.0k | 24.3k | 62 | ✓ |
| splitAt3 | 6 | TO(4) | TO(4) | 265.7k | 163.0k | 422.4k | 722.5k | 5496 |  |
| nthIcr1 | 2 | 0.0 | 0.0 | 83 | 54 | 642 | 655 | 1 | ✓ |
| nthIcr2 | 2 | 0.0 | 0.0 | 83 | 59 | 575 | 588 | 1 | ✓ |
| nthIcr3 | 2 | 0.0 | 0.0 | 48 | 22 | 260 | 263 | 1 | ✓ |
| containsEdge1 | 5 | 3.6 | 2.2 | 11.2k | 5.8k | 15.2k | 27.7k | 284 | ✓ |
| containsEdge2 | 5 | 4.6 | 6.3 | 13.3k | 13.4k | 23.7k | 56.2k | 284 | ✓ |
| containsEdge3 | 6 | TO(4) | TO(4) | 432.8k | 397.1k | 92.5k | 613.8k | 6509 |  |
| appendN1 | 2 | 0.0 | 0.0 | 39 | 18 | 480 | 576 | 4 | ✓ |
| appendN2 | 3 | 0.2 | 0.1 | 685 | 122 | 3.4k | 6.5k | 59 | ✓ |
| appendN3 | 4 | 1.6 | 1.2 | 3.5k | 1.4k | 8.8k | 26.4k | 320 | ✓ |
| splitStr1 | 5 | 0.1 | 0.1 | 128 | 162 | 650 | 954 | 15 | ✓ |
| splitStr2 | 5 | 0.1 | 0.1 | 132 | 189 | 662 | 1.0k | 15 | ✓ |
| splitStr3 | 4 | 0.0 | 0.0 | 69 | 58 | 550 | 610 | 4 | ✓ |
| lookUpRange1 | 2 | 0.0 | 0.0 | 12 | 11 | 255 | 255 | 0 | ✓ |
| lookUpRange2 | 5 | 0.1 | 0.1 | 248 | 245 | 504 | 539 | 2 | ✓ |
| lookUpRange3 | 5 | 0.1 | 0.1 | 247 | 244 | 504 | 539 | 2 | ✓ |
| map1 | 2 | 0.0 | 0.0 | 61 | 49 | 639 | 639 | 0 | ✓ |
| map2 | 2 | 0.0 | 0.0 | 65 | 53 | 657 | 657 | 0 | ✓ |
| map3 | 3 | 0.2 | 0.1 | 258 | 77 | 2.3k | 2.5k | 10 | ✓ |
| mapDouble1 | 2 | 0.0 | 0.0 | 62 | 50 | 670 | 670 | 0 | ✓ |
| mapDouble2 | 2 | 0.0 | 0.0 | 60 | 48 | 658 | 658 | 0 | ✓ |
| mapDouble3 | 2 | 0.0 | 0.0 | 60 | 48 | 658 | 658 | 0 | ✓ |
| applyNAdd1 | 2 | 0.0 | 0.0 | 100 | 54 | 473 | 545 | 6 | ✓ |
| applyNAdd2 | 3 | 0.2 | 0.1 | 1.7k | 406 | 2.4k | 4.4k | 71 | ✓ |
| applyNAdd3 | 4 | 2.0 | 1.0 | 20.7k | 8.2k | 8.4k | 18.4k | 250 | ✓ |
| applyNInv1 | 3 | 0.8 | 0.6 | 949 | 862 | 4.2k | 4.4k | 4 | ✓ |
| applyNInv2 | 3 | 0.7 | 0.6 | 891 | 801 | 4.0k | 4.2k | 4 | ✓ |
| applyNInv3 | 5 | TO(4) | TO(4) | 114.0k | 84.2k | 248.1k | 275.2k | 442 |  |
| applyList1 | 3 | 0.0 | 0.0 | 87 | 27 | 371 | 419 | 16 | ✓ |
| applyList2 | 3 | 0.0 | 0.0 | 89 | 29 | 377 | 425 | 16 | ✓ |
| applyList3 | 2 | 0.0 | 0.0 | 19 | 18 | 321 | 321 | 0 | ✓ |

solved: with Similarity 38/42, -nosim 38/42.
benchmarks solved by both taking ≥ 1 s: 8; time with/without Similarity: 211.6s / 289.0s; states 454434 / 849897.

## A (commit 01a475e+A (uncommitted: element probes, informative-only similarity)): with Similarity vs -nosim

T in seconds (TO(n) = timeout at 300 s after size n), #SMT = SMT queries, |Q| = states created, merged = transitions merged by Similarity.

| Benchmark | calls | T sim | T nosim | #SMT sim | #SMT nosim | \|Q\| sim | \|Q\| nosim | merged | sol. |
|---|---|---|---|---|---|---|---|---|---|
| nth1 | 4 | 8.7 | 9.1 | 9.5k | 4.9k | 58.4k | 103.5k | 1925 | ✓ |
| nth2 | 5 | 104.8 | 81.7 | 106.5k | 47.7k | 246.1k | 528.1k | 17171 | ✓ |
| nth3 | 6 | TO(4) | TO(4) | 101.8k | 49.3k | 462.8k | 635.0k | 16749 |  |
| revAppend1 | 2 | 0.0 | 0.0 | 23 | 23 | 221 | 221 | 0 | ✓ |
| revAppend2 | 2 | 0.0 | 0.0 | 36 | 36 | 251 | 251 | 0 | ✓ |
| revAppend3 | 3 | 0.0 | 0.0 | 35 | 35 | 248 | 248 | 0 | ✓ |
| revZip1 | 2 | 0.0 | 0.0 | 162 | 162 | 878 | 878 | 0 | ✓ |
| revZip2 | 2 | 0.0 | 0.0 | 132 | 132 | 752 | 752 | 0 | ✓ |
| revZip3 | 2 | 0.1 | 0.1 | 170 | 170 | 902 | 902 | 0 | ✓ |
| splitAt1 | 5 | 2.0 | 2.0 | 3.4k | 3.5k | 19.5k | 26.5k | 35 | ✓ |
| splitAt2 | 5 | 1.7 | 1.6 | 3.1k | 3.1k | 17.9k | 24.3k | 35 | ✓ |
| splitAt3 | 6 | TO(4) | TO(4) | 156.0k | 140.7k | 504.9k | 682.8k | 5827 |  |
| nthIcr1 | 2 | 0.0 | 0.0 | 108 | 106 | 642 | 655 | 1 | ✓ |
| nthIcr2 | 2 | 0.0 | 0.0 | 115 | 115 | 575 | 588 | 1 | ✓ |
| nthIcr3 | 2 | 0.0 | 0.0 | 37 | 35 | 260 | 263 | 1 | ✓ |
| containsEdge1 | 5 | 3.5 | 2.4 | 12.0k | 6.1k | 17.4k | 27.7k | 329 | ✓ |
| containsEdge2 | 5 | 4.6 | 6.1 | 14.3k | 13.8k | 26.5k | 56.2k | 329 | ✓ |
| containsEdge3 | 6 | TO(4) | TO(4) | 452.3k | 416.8k | 99.6k | 613.8k | 3623 |  |
| appendN1 | 2 | 0.0 | 0.0 | 59 | 53 | 489 | 576 | 3 | ✓ |
| appendN2 | 3 | 0.2 | 0.1 | 389 | 278 | 3.7k | 6.5k | 59 | ✓ |
| appendN3 | 4 | 1.0 | 1.4 | 1.9k | 1.6k | 13.1k | 23.4k | 250 | ✓ |
| splitStr1 | 5 | 0.1 | 0.1 | 109 | 162 | 650 | 954 | 15 | ✓ |
| splitStr2 | 5 | 0.1 | 0.1 | 113 | 189 | 662 | 1.0k | 15 | ✓ |
| splitStr3 | 4 | 0.0 | 0.0 | 55 | 58 | 550 | 610 | 4 | ✓ |
| lookUpRange1 | 2 | 0.0 | 0.0 | 11 | 11 | 255 | 255 | 0 | ✓ |
| lookUpRange2 | 5 | 0.1 | 0.1 | 275 | 245 | 539 | 539 | 0 | ✓ |
| lookUpRange3 | 5 | 0.1 | 0.1 | 274 | 244 | 539 | 539 | 0 | ✓ |
| map1 | 2 | 0.0 | 0.0 | 72 | 72 | 639 | 639 | 0 | ✓ |
| map2 | 2 | 0.0 | 0.0 | 76 | 76 | 657 | 657 | 0 | ✓ |
| map3 | 3 | 0.1 | 0.1 | 185 | 173 | 2.4k | 2.5k | 6 | ✓ |
| mapDouble1 | 2 | 0.0 | 0.0 | 73 | 73 | 670 | 670 | 0 | ✓ |
| mapDouble2 | 2 | 0.0 | 0.0 | 71 | 71 | 658 | 658 | 0 | ✓ |
| mapDouble3 | 2 | 0.0 | 0.0 | 71 | 71 | 658 | 658 | 0 | ✓ |
| applyNAdd1 | 2 | 0.0 | 0.0 | 66 | 54 | 473 | 545 | 6 | ✓ |
| applyNAdd2 | 3 | 0.1 | 0.1 | 550 | 406 | 2.3k | 4.4k | 75 | ✓ |
| applyNAdd3 | 4 | 1.1 | 1.1 | 8.2k | 8.2k | 8.2k | 18.4k | 882 | ✓ |
| applyNInv1 | 3 | 0.7 | 0.7 | 955 | 958 | 4.4k | 4.4k | 1 | ✓ |
| applyNInv2 | 3 | 0.6 | 0.7 | 894 | 897 | 4.2k | 4.2k | 1 | ✓ |
| applyNInv3 | 5 | TO(4) | TO(4) | 83.0k | 82.2k | 263.8k | 263.3k | 403 |  |
| applyList1 | 3 | 0.0 | 0.0 | 41 | 27 | 398 | 419 | 7 | ✓ |
| applyList2 | 3 | 0.0 | 0.0 | 43 | 29 | 404 | 425 | 7 | ✓ |
| applyList3 | 2 | 0.0 | 0.0 | 25 | 25 | 321 | 321 | 0 | ✓ |

solved: with Similarity 38/42, -nosim 38/42.
benchmarks solved by both taking ≥ 1 s: 8; time with/without Similarity: 127.3s / 105.4s; states 407048 / 808104.

## base vs A (both with Similarity)

| Benchmark | T base | T A | #SMT base | #SMT A | \|Q\| base | \|Q\| A | merged base | merged A |
|---|---|---|---|---|---|---|---|---|
| nth1 | 12.2 | 8.7 | 20.6k | 9.5k | 61.5k | 58.4k | 1068 | 1925 |
| nth2 | 184.9 | 104.8 | 305.3k | 106.5k | 307.5k | 246.1k | 12813 | 17171 |
| nth3 | TO(4) | TO(4) | 315.6k | 101.8k | 355.6k | 462.8k | 12813 | 16749 |
| splitAt1 | 1.4 | 2.0 | 2.5k | 3.4k | 15.3k | 19.5k | 62 | 35 |
| splitAt2 | 1.3 | 1.7 | 2.3k | 3.1k | 14.0k | 17.9k | 62 | 35 |
| splitAt3 | TO(4) | TO(4) | 265.7k | 156.0k | 422.4k | 504.9k | 5496 | 5827 |
| containsEdge1 | 3.6 | 3.5 | 11.2k | 12.0k | 15.2k | 17.4k | 284 | 329 |
| containsEdge2 | 4.6 | 4.6 | 13.3k | 14.3k | 23.7k | 26.5k | 284 | 329 |
| containsEdge3 | TO(4) | TO(4) | 432.8k | 452.3k | 92.5k | 99.6k | 6509 | 3623 |
| appendN3 | 1.6 | 1.0 | 3.5k | 1.9k | 8.8k | 13.1k | 320 | 250 |
| applyNAdd3 | 2.0 | 1.1 | 20.7k | 8.2k | 8.4k | 8.2k | 250 | 882 |
| applyNInv3 | TO(4) | TO(4) | 114.0k | 83.0k | 248.1k | 263.8k | 442 | 403 |

(rows where both versions solve in under 1 s are omitted)
