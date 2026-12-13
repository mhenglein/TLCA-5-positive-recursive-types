# Size-16 target proof review

The general callback uses a unary constructor parameter, so its result
is an Fω judgment. The finite type search is outside Lean. Its successful
outputs have to pass Q115SystemFCert.infer in the empty contexts.
Each batch first checks that erasure gives the separately emitted term
list. The eight other terms are a list of literal raw subjects whose
types are checked against the corresponding theorems. Their target
typings do not imply membership in the strict certificate table.

The original ordered input has 1,435 distinct terms. The replay checks
its digest and the positions of the eight exceptions before splitting
the list. Independent review found the first version only established the
concatenated result. The revised theorem uses the original order in the
[published manifest](../research/work/Q110/strict-sixteen/subjects.jsonl).
The kernel checks `partitionExact` at the eight distinct indices.
`classified` lifts any list member through the indexed partition.
The export comparison and uniqueness check remain outside Lean. The graph is not
a premise of the resulting target theorem.

Lean 4.33.1 built the general module from clean dependencies. The
[replay](../research/work/Q110/strict-sixteen/replay.py) checked it,
the 12 generated modules and the aggregate with leanchecker. Its eleven
axiom checks passed. The counts and exact partition need no axioms. The general callback
and step use propext. The other seven statements use propext and
Quot.sound.

[Statement](../research/claims/C168.md) · [Evidence](../research/work/Q110/strict-sixteen/attempt.md)
