# Verification of closed separator sizes

## The 25-node upper bound

Expand K = λr z.r and F = λg y.g (λz.g (g y)). The abstraction binding a contributes one node, and the application binding f contributes an application and a lambda. The body f (λr.r (a (f K))) has 12 nodes and F has 10. The sum is 25. Every variable occurrence has a binder. In the positive derivation r has R, so unfolding it permits application to a (f K) at o.

For the target, inspect `suppliedInstance` under a lambda, an application and constructor generalization. It tracks the original variable with an incremented binder distance under a lambda. Each actual argument can use a separate environment and a separate constructor substitution. In the displayed term, the peel is the outer call and K is two applications below its binder. The generic body of F has both gaps at this same variable. Zero leading arrows and every constructor telescope ending in an arrow are covered by the original obstruction. The existential conclusion includes closure, a strict size comparison, positive typability and unrestricted Fω non-typability. [Formal certificate](../formal/Problem5/Work/Q110Compact.lean) · [Original obstruction](../formal/Problem5/Work/Q109TelescopeObstruction.lean)

Direct build and `leanchecker` replay passed on the scoped proof. The readback of `shorterThan28` uses only `propext`, `Classical.choice` and `Quot.sound`.
