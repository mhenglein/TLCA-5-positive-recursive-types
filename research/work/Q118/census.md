# Size-fifteen census

Each variable occurrence, abstraction and application contributes one node. The scan visits 12,190,623 closed raw terms of exactly fifteen nodes. The independent counting recurrence gives the same total.

| Cases | Count |
|---|---:|
| Covered by the first sound test | 12,118,579 |
| Additional ordinary Fω typings | 43,678 |
| Graph-positive residuals with strict F typings | 642 |
| Residuals with a detected negative cycle | 27,724 |

Among the 642 graph-positive terms, 32 have no conflicting heads, 5 have one, 142 have two, 342 have three and 121 have four. The counts use the least producer-deterministic quotient. Every exceptional term is emitted once. The scanner checks the endpoints and input parity of each reported negative walk. [Scanner](scout.py) · [Lean generator](scan.lean)

Run `python3.12 -B research/work/Q118/scout.py 15 --show-terms` for the ordered JSONL and totals. Run `python3.12 -B research/work/Q118/check_positive.py` to compare the 642 original subjects with the checked Lean table. To reuse the output, pass `--export` and the path to that JSONL file to the latter command. [Typing certificates](../../../formal/Problem5/Work/Q118Positive.lean)

The generator visits the all-variable projections first, then decreasing counts of leading lambdas. For a first application it iterates through increasing operator sizes and enumerates both operands at their actual binder depth. At size fourteen this yields byte-for-byte equality with all 4,995 ordered JSON records from the previous generator. SHA-256 of the JSON lines, including their trailing newlines, is `20b1d50e5216cb58b818c1d4e3d02872558bbfcd879580b65d4d6238f55de5d3` at size fourteen and `c60f7ef5fd68f8787e359b80f6285c7a22dbd273f953cf7ff4c9f681fd6fd094` at size fifteen. [Original generator](../Q110/finite-typing/residual_graphs.py)

All 642 target typings and 27,724 source exclusions are kernel-checked on the exact raw tables. Lean separately proves coverage for every closed term of size fifteen. The counts above come from the scan. [Negative certificates](../../claims/C160.md) · [Universal theorem](../../claims/C172.md) · [Replay](coverage/attempt.md)
