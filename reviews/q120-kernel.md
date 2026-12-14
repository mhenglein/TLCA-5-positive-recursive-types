# Independent review of the second traversal

[Proof](../research/claims/C186.md) ·
[Reproduction and audit](../research/work/Q120/kernel.md)

## General argument

The reviewer of [Q120Flexible](../formal/Problem5/Work/Q120Flexible.lean)
checked the distinction between an inference success and a success
that preserves membership in the family. The short lambda cases
distinguish the retained binder from any captured variable.
The reader for [Q120Arity](../formal/Problem5/Work/Q120Arity.lean)
checked stability under arbitrary substitutions, weakening of the
bound by minimum, generalization over an actual fresh variable, and
use of the alternative fixed input only when the abstraction is
given power zero. No assignment of indices is guessed by these tests.

Two readers checked the [padding proof](../formal/Problem5/Work/Q120Padding.lean).
Minimality among all closed competitors is used for the original
term. It would be circular to assume it for the padded term.
The local argument condition requires special care. The old scope
bounds the function index at an alleged new prefix call, so that
call was already present before extending the prefix. All redex
tests use only the unchanged body and local depth. Source weakening
and target inversion allow independently chosen environments.
The contradiction for W is the index 1 in the scope of just one
binder after removing its outer lambda. V has no such outer lambda.

The conclusion `Least m` in the final equivalence entails a universal
bound over all closed competitors. From leastness one uses W to bound
the size above by 18. Starting with a match to W or V one uses the
new lower bound to show leastness. The
[named comparison](../research/work/Q120/names.md) uses one positive
translation and the two direct derivations, together with the full
closed target correspondence. No general positive equivalence is
needed.

## Evidence

The graph reader checked that every merge recomputes both heads
and that walks are checked against the resulting edges, including
the terminal site and odd input parity. Redundant valid merges
cannot cause a false exclusion. An independent check sampled every
301st term in the second export. All 626 sample verdicts agreed
with a separate congruence and parity computation. All 367 sampled
negative hints passed that check. Six malformed variants of each
negative hint were rejected by the independent verifier. This sample
is a diagnostic. Every actual certificate requires verification in
Lean, including its parity.

The reviewer of [the join](../research/work/Q120/join.py) traced
the dependencies from literal shape lists to the row theorem.
The crucial implication only holds for a candidate satisfying the
separator hypothesis. It is sufficient for `byRows` since the same
hypothesis is present in `Resolved`. The two enumerations need
not have identical residual sets. [crosscheck.py](../research/work/Q120/crosscheck.py)
accounts for their differences.

A separate recurrence on the split rules gives 393 pieces. There
are 165 nonempty pieces and 114 empty pieces inside nonempty splits.
Each of the 114 wholly empty splits also contributes one empty piece.
The theorem `conclude` checks actual lengths and every piece index.
A purported empty split instead needs equality with the empty list
for the full generator. There must be 62 split modules after both
families of 345 blocks, followed by the row and conclusion modules.

The reviewers inspected proofs, generated interfaces and control
logic. The integrator checked that the base library already included
Q006NormalAssignment and Q007 and that the five additional helpers
sufficed. The 155 base project modules in the import closure had
identical object hashes in the isolated run and the Lake build.
An interruption receipt is only a local cache and cannot establish
a theorem or certify the whole transitive library.

The final audit at code revision
`30f02a86226d0bb12d1f2d49699eb7259f860b6c` passed all 754 modules.
The [receipt summary](../research/work/Q120/kernel.md#replay-and-axiom-audit)
gives the three cumulative hashes and all nine axiom results. A
separate readback recomputed the hashes from disk and matched the
actual order, including the final source, with the versioned runner.
The 6,041 kernel decisions break down as 2,485 generation checks,
2,756 hint batches, 345 term-list comparisons, 279 piece equalities,
62 length checks and 114 empty splits. The full theorem has no
finite premise. No blocking mathematical issue remained.
