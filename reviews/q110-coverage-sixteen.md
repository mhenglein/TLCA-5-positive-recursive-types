# Review of the restricted size-16 traversal

An independent source review checked both helper modules and the index
generator. The induction on the body considers any number of leading
lambdas. A variable body is impossible by Q110Head.notProjection.
Both application children occur among the shapes at their actual
sizes. Positivity of both sizes gives precisely k = 0 through 13 and
operator size below 15. The range includes empty buckets.

Every legal assignment satisfying the necessary tests survives
the traversal. A projection limits an operator to local indices only
when the operator is itself a variable. The outside test does not
propagate past a lambda. Splitting into chunks has no bearing on which
assignments the kernel checks. The size-15 inference shortcut supplies
one-way soundness and an unsuccessful shortcut checks all remaining
assignments.

The reviewer identified a distinction between checking row decisions and
proving the table equalities. The rows do not import the exactness module.
The full replay includes it separately, and the final proof uses both
equalities. The script now requires the two canonical ordered subject
hashes and a matching negative replay receipt. No scan count is used as
a theorem of coverage. See the [checkpoint and reproduction](../research/work/Q110/coverage-sixteen/attempt.md).

## Boundary and composition review

At 5b4fb87 an independent reader checked the seven symbolic buckets.
A two-node operator has a variable body. At three nodes a variable-headed
application fails the surface test, leaving two lambdas and one variable.
Neither operator can duplicate its argument. With k = 0 and i = 14,
the one-node argument is out of scope. These proofs apply to any test.

The reader checked the reduction to four alternatives for a least
separator and the separate use of the size-15 lower bound. The review
also identified two missing preflight checks. The runner now reads
the earlier size-15 and C168 axiom logs and audits both axiom-free
C168 partition and count equalities again. The negative input has a
separate receipt. These checks supplement kernel replay. The combined
theorem was still pending during this review.
