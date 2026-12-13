# Review of the head redex condition

The quantifier in Least ranges over closed competitors only. Reclosing
the operand with all k leading binders, including unused ones, still
produces a smaller term. The proof never assumes an open separator
would be a smaller closed witness without accounting for those binders.

The frame permits both application directions and no additional lambda.
A generalization changes the kind context but preserves bottom in each
leading declaration. The backwards implication keeps the result type
in the application frame. This is essential for a redex with pending
arguments. The proof does not extend that implication to erasure
beneath an arbitrary local binder.

The head statement follows only for a maximal prefix. The more general
passes condition by itself also allows bare projections. notProjection
rules those out separately. A passing term need not separate.

From formal with LEAN_NUM_THREADS=1, Lean 4.33.1 built
Problem5.Work.Q110Head from clean dependencies. The pinned
`lake env leanchecker Problem5.Work.Q110Head` replay passed. The eight
proof statements use propext, Classical.choice and Quot.sound. The
five Boolean controls together use propext only. The counting recurrence
and the independent named enumeration through size 12 are computational.

[Theorem](../research/claims/C166.md) · [Proof](../formal/Problem5/Work/Q110Head.lean)
