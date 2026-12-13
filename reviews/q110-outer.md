# Review of the leading-parameter rule

The source statement starts with an arbitrary valid positive context. At
each of the k leading lambdas, inversion can pass through fold or unfold.
The fresh declaration goes at the end of the resulting list. At local
depth l its index is l+k. The saved node count is strictly positive
even when the argument has only one node.

The target implication goes from a typing of the shorter term back to
the original. Only leading variables need bottom types. Generalization
renames types in the environment, so the proof checks that renaming
preserves bottom. Under a lambda, the new local declaration may have
any proper type. The availability hypothesis covers that actual context.
Removing the extra binder uses the scope of the original body.

The theorem least quantifies over closed competitors. Its Boolean test
identifies a subset of possible replacements. It makes no completeness
claim about that subset. The four controls include a locally bound
argument, a local operator, an empty leading prefix and a projection.

Lean 4.33.1 built the module from a clean dependency directory and
leanchecker replayed it. All ten new audit declarations matched the
expected sets. The two main theorems use propext, Classical.choice and
Quot.sound. The planning counts use a separate recurrence and are
outside this Lean audit.

[Proof](../formal/Problem5/Work/Q110OuterCall.lean) · [Statement](../research/claims/C165.md)
