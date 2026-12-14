# Review of the classification by finite evaluation

Scope on 14 December 2026 was [C185](../research/claims/C185.md),
including the [evidence record](../research/work/Q120/coverage.md).
The [direct case review](q120-direct.md) covers C184. Independent
readers checked separate parts of the proof. The integrator ran
the builds and finite replays.

## Necessary tests

The coverage reader checked the inherited leastness assumptions,
the extra tests below local binders and the difference between a
surface and an interior application. The lower bound is needed for
the step from an arbitrary size-18 separator to a least one. The
root split with k = 0 and i = 15 is allowed. A right child of size
one requires a positive prefix and rules out a lambda on the left.
The demand parameter on entering a surface operator is two. Passing
a nested lambda keeps the reference to that same binder.

Missing, extra and incorrect evidence are tested separately. The
strict checker compares the erased term before applying the embedding.
The unary computation returns actual derivable roles. Neither the
supplier of types nor unsuccessful inference is trusted. No completeness
assumption on the list of supplied certificates occurs in the theorem.
The evaluation of the exact sweep is the computational premise of C185.

## Negative tests and enumeration

A separate reader traced the allocation intervals, shadowing, the
use of arrow injectivity and the periodic-path contradiction. Closure
is essential. For the open application of index 0 to index 1, default
site zero at both lookups could introduce a spurious loop. The theorem
requires closure, supplied by the candidate hypothesis. No open
typing is ruled out this way.

The independent census reader checked the slot recurrence, the
absolute binder numbers, the test of immediate operator position
against the preceding prefix symbol and the distinction between
two local dependencies. A local binder in an argument which was
already in scope at application position p has position in
[root,p). The argument can use such a binder and have a redex or
a call of a local binder at a different position. An alleged I or K
must return its own first parameter. Both projection tests now
check this, repairing the discrepancies recorded in the evidence.

For 18 nodes the 36 graph sites fit in the 64-bit masks. A shape with
v variables has 19−2v lambdas. Its filling count is at most
(19−2v)ᵛ ≤ 117,649, and even 3¹⁸ times this bound fits in 64 bits.
The representation of scheme stacks has a checked overflow guard.
Acyclic and odd graphs are counted separately. The second implementation
omits the repeated-head and uniform depth shortcuts. Agreement is
on both whole sets, allowing for order. A further readback decoded
the table of 30,985 terms, including the terms paired with proofs and
the concatenation order. The digests matched. Its kernel proof
applies under table membership only.

## Source rules

One reader checked [Q120Named](../formal/Problem5/Work/Q120Named.lean)
and [Q120Names](../formal/Problem5/Work/Q120Names.lean), including
lookup under shadowing, constructor β conversion, pointwise context
α-renaming at generalization and the ambient-list quantifier for the
named subject. The total extension of the name map outside the context
is used for raw intermediate constructors. Lookup within the declared
part stays injective. No bound on kind order is introduced.

Another reader checked [Q120NamesSource](../formal/Problem5/Work/Q120NamesSource.lean)
and the [comparison](../research/work/Q120/names.md). Positive type
binders use names while term binders remain indexed. A fresh binder,
an unchanged subtree and explicit α-renaming cover capture-free
replacement. The signed-occurrence test handles shadowing. The proof
needs translation to the indexed positive judgment for arbitrary
subjects and the two direct named assignments in the other direction.
This suffices since the target correspondence works both ways for
closed terms. No general reverse translation for positive types is
claimed.

No blocking defect remained in the reviewed scope. The executable
sweep and the kernel proof about the common table are separate pieces
of evidence. This review does not certify any larger generated
traversal.
