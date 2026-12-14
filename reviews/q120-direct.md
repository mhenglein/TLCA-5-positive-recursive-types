# Independent review of the 25 subjects

An independent reader parsed the term literals, reconstructed all 25
from named expressions, and compared both ordered lists with the
[original JSONL](../research/work/Q110/residual18/subjects.jsonl).
The SHA-256 is
`28e7296972df732d586e5bb5a6521ea4f5ad1c1c23985ac98da9269322619a29`.
All are closed, distinct and of size 18. Rows 12 and 13 have six
variable occurrences, seven lambdas and five applications. The others
have seven, five and six respectively.

The reader checked the full declaration of x through generalization,
the exchange at abstraction and weakening of the closed argument in
[Q120Pair](../formal/Problem5/Work/Q120Pair.lean). The proof applies
to all well-formed contexts and result types at arbitrary finite
kinds. Neither a β-step nor a converse to subject reduction is used.
The roots distinguish the α-classes even though the terms have a
common β-reduct.

The reader checked the three uses of D(F), both projection types,
the two opposite placements of padding, and the intermediate type
for the captured argument. The captured binder and the seed occupy
opposite positions in rows 1 and 2. The whole declaration is passed
to a in rows 24 and 25. The prior strict certificate theorem and the
embedding preserve the erased term. The exact partition is given
in [C184](../research/claims/C184.md). No strict F impossibility
is concluded from a higher-kind proof. No defect was found.

The reader inspected the proof sources. The integrator ran the
[compilation, kernel replay and axiom audit](../research/work/Q120/attempt.md).
The partition theorem assumes membership in the list. Coverage
requires separate evidence.
