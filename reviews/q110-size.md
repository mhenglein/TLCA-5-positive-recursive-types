# Verification of closed separator sizes

## The 25-node upper bound

Expand K = λr z.r and F = λg y.g (λz.g (g y)). The abstraction binding a contributes one node, and the application binding f contributes an application and a lambda. The body f (λr.r (a (f K))) has 12 nodes and F has 10. The sum is 25. Every variable occurrence has a binder. In the positive derivation r has R, so unfolding it permits application to a (f K) at o.

For the target, inspect `suppliedInstance` under a lambda, an application and constructor generalization. It tracks the original variable with an incremented binder distance under a lambda. Each actual argument can use a separate environment and a separate constructor substitution. In the displayed term, the peel is the outer call and K is two applications below its binder. The generic body of F has both gaps at this same variable. Zero leading arrows and every constructor telescope ending in an arrow are covered by the original obstruction. The existential conclusion includes closure, a strict size comparison, positive typability and unrestricted Fω non-typability. [Formal certificate](../formal/Problem5/Work/Q110Compact.lean) · [Original obstruction](../formal/Problem5/Work/Q109TelescopeObstruction.lean)

Direct build and `leanchecker` replay passed on the scoped proof. The readback of `shorterThan28` uses only `propext`, `Classical.choice` and `Quot.sound`.

## The 24-node upper bound

Replacing the three-node K by the two-node identity removes one variable binder. Identity is positively typable at G by ordinary abstraction. The handwritten spelling and the Lean subject agree, and the semantic fact used from the new supplier is that returning its argument preserves any lower bound on right-spine length. The fourth case now uses the gap of one lambda. This gives the strict inequality that used to come from K. At zero arrows any term beginning with a lambda is excluded. Both original K theorems use the generalized proof as a special case. [Proof by cases](../research/work/Q110/compact/identity.md)

The independent seed-free proposal keeps K and drops the old seed binder. Its generic callback forces its seed value Z to satisfy Z = Z → E. The negative-input loop excludes every positive recursive typing for that distinct term. [Checked negative control](../formal/Problem5/Work/Q110Shorter.lean)

Lean returned 24 on the new witness and kernel-replayed its combined existential proof. The axiom readback again gave only `propext`, `Classical.choice` and `Quot.sound`.

## The global lower bound

The enumerator’s membership lemma recurses on a scoped subject. A variable appears in the range of legal indices. A lambda increments the scope. An application picks the split at its actual left size. Positive typing in any context rules out a literal self-call by the arrow input equation. The partial type assigner has a soundness proof for every fuel, every successful answer and every kind context. The finite check uses kernel `decide`. It covers every closed raw term through ten nodes, including the 7,558 terms of size ten. Scope is independent of the context used in the positive derivation. [Lean proof and theorems](../formal/Problem5/Work/Q110FiniteTyping.lean)

An independent structural argument uses three distinct conflicting heads to force at least three literal lambdas. This proof gives a necessary shape condition for searching above the numeric floor. [Conflict heads and literal lambdas](../formal/Problem5/Work/Q110LowerBound.lean)

The separate literal identity/peel census uses an independently implemented grammar count. Its odd directed walks are checked against the merged graph. The 1,068 failures concern only the stated family. Q111 asks for the full syntax-to-graph coverage to be checked in Lean. [Exact family](../research/work/Q110/compact/census.md)

## The 22-node one-gap control

The positive derivation still uses the recursive stream type. The independent Fω derivation gives the shared function one universally quantified unary constructor, specialized at identity and at a constant at the two call sites. Read back the combined statement to check the same syntax, exact size, closure and both typings. [Source and callback proofs](../formal/Problem5/Work/Q110Shorter.lean) · [Combined target certificate](../formal/Problem5/Work/Q110OneGapTarget.lean)

## Exact size eleven and the global minimum

Of 31,092 closed terms at this size, the first sound filter leaves 41. The second checker constructs ordinary Fω typings for 26 and the positive source equations exclude the remaining 15. Each exclusion derives a two-edge input/output cycle from the original raw term in an arbitrary valid context. The final coverage test runs inside Lean using `decide`. The public `minimumBounds` statement exhibits an attained least size and proves both inequalities for it. [Global lower bound](../formal/Problem5/Work/Q110SizeEleven.lean) · [Raw source exclusions](../formal/Problem5/Work/Q110NegativeEleven.lean)

The numerical certificate now checks each outer shape separately. Removing all leading lambdas leaves either a variable or an application. The original size fixes the application's right size once the left size and binder count are known. Each emitted obligation has at most 2,522 terms. On macOS the combined module used 2.03 GiB maximum resident memory to build and 1.12 GiB for independent kernel replay. The original single reduction used over 11 GiB during replay. Both versions return the same theorem and the same three standard axioms.
