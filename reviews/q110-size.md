# Verification of closed separator sizes

## The 25-node upper bound

Expand K = λr z.r and F = λg y.g (λz.g (g y)). The abstraction binding a contributes one node, and the application binding f contributes an application and a lambda. The body f (λr.r (a (f K))) has 12 nodes and F has 10. The sum is 25. Every variable occurrence has a binder. In the positive derivation r has R, so unfolding it permits application to a (f K) at o.

For the target, inspect `suppliedInstance` under a lambda, an application and constructor generalization. It tracks the original variable with an incremented binder distance under a lambda. Each actual argument can use a separate environment and a separate constructor substitution. In the displayed term, the peel is the outer call and K is two applications below its binder. The generic body of F has both gaps at this same variable. Zero leading arrows and every constructor telescope ending in an arrow are covered by the original obstruction. The existential conclusion includes closure, a strict size comparison, positive typability and unrestricted Fω non-typability. [Formal certificate](../formal/Problem5/Work/Q110Compact.lean) · [Original obstruction](../formal/Problem5/Work/Q109TelescopeObstruction.lean)

Direct build and `leanchecker` replay passed on the scoped proof. The readback of `shorterThan28` uses only `propext`, `Classical.choice` and `Quot.sound`.

## The 24-node upper bound

Replacing the three-node K by the two-node identity removes one variable binder. Identity is positively typable at G by ordinary abstraction. The handwritten spelling and the Lean subject agree, and the semantic fact used from the new supplier is that returning its argument preserves any lower bound on right-spine length. The fourth case now uses the gap of one lambda. This gives the strict inequality that used to come from K. At zero arrows any term beginning with a lambda is excluded. Both original K theorems use the generalized proof as a special case. [Proof by cases](../research/work/Q110/compact/identity.md)

The independent seed-free proposal keeps K and drops the old seed binder. Its generic callback forces its seed value Z to satisfy Z = Z → E. The negative-input loop excludes every positive recursive typing for that distinct term. [Checked negative control](../formal/Problem5/Work/Q110Shorter.lean)

Lean returned 24 on the new witness and kernel-replayed its combined existential proof. The axiom readback again gave only `propext`, `Classical.choice` and `Quot.sound`.
