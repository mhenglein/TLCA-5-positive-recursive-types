# Review of size-15 coverage

**Final independent review passed.** The reader checked the complete
row range, projection, scope of every filling, equality with both
certificate lists, replay logs, receipt and 17 axiom checks. The
proof needs no assumption of disjointness or complete type inference.
The pending steps below describe earlier checkpoints. See the
[completed replay](#completed-kernel-replay).

## First independent reading, 13 December 2026

The reviewer checked the bound on repeated bottom arguments against the
private Q110 definitions. For example, the three-argument first projection
applied to bottom returns the same two nested constant schemes as its body
under a bottom binding. The shortcut gives success of the original first
test. Its failure says nothing about typability.

The reviewer checked the two inductions from Q115 and the new size arithmetic.
The first application leaves 14-k nodes for its operands. The rows require
0 through 12 leading lambdas and left sizes 0 through 13, including empty
buckets. A projection has 14 leading lambdas and its own proof.

The reviewer also checked that a successful tree lookup verifies exact
term equality. This implication alone cannot prove coverage. The finite
row decisions must succeed, and the two inorder lists must equal the
actual Q118 certificate subjects. The final composition and full replay
remain pending at this checkpoint.

## Independent composition review

At 6ebfbe2 the reviewer read the generated proof construction and the final
theorems. The 13 rows of 14 buckets have the required ranges. The separate
projection check handles the all-lambda case. The shortcut needs only
one-way soundness. Equality of the 64 negative lists and the positive list
ties successful tests to the actual imported predicates. The final theorem
quantifies over arbitrary closed terms, including every legal filling of
each shape. Its application to the earlier bound uses the identical syntax.

The reviewer suggested checking the C160 receipt more closely. The runner
now requires the canonical export digest, both complete module lists, and
both aggregate statuses. A local control accepted the genuine receipt
and rejected a wrong hash, a failed overall status, a missing compilation,
a repeated part, and either missing aggregate success. The receipt is a
preflight check. Lean still proves the subject equalities.

The independent reading found no defect in the proposed composition. At
that point the four largest rows and final replay had yet to finish.

## Boundary review

A further independent reading checked Q118Zero.lean. With no prefix
the singleton variable shape in either operand is uninhabited. The
left and right theorems discharge operator sizes 1 and 13 without
expanding the large opposite shape list. The generator uses the
original one-bucket proof for 0 and 2 through 12. All 14 statements
are required by the same AllFrom proof. The two shortcut lemmas passed
kernel replay and axiom checks. Their success does not settle the other
splits. The row and final checks were separate obligations at that point.

## Completed kernel replay

The final readback of `Q118SizeFifteen.exhaustive` requires only
`InScope 0 m` and `nodes m = 15`. Its two membership alternatives
use the original `negativeCases` and `terms` declarations. The printed
proof uses both list equalities and applies the general exhaustion
theorem to the checked rows and projection case. The printed
`minimumBounds` has no premises. The earlier conditional test played
no part in this replay. The runner audited all 17 axiom sets and the
source comparison matched all 25 files including the final composition.
The [record](../research/work/Q118/coverage/attempt.md) includes the
interruption and the digest of the actual inputs.
