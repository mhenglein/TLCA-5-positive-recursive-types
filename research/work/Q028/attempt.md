# Growing prefixes exclude the W domain

Master thread, Q028, base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`. Completed for the repository target.

Let W=λx y.x x and D=λx.x x x. Consider a fixed Fω derivation Δ;Γ⊢M:A with well-kinded Γ. Exact-context subject reduction preserves A along each finite β-reduction. Constructor normalization bounds the number of leading lambdas of any inhabitant of A. Hence a single bound works for every reduct of M. This argument allows arbitrary finite constructor kinds.

W W takes one β-step to λy.W W. A closed copy of W W under the binder takes the same step again. Induction gives exactly n leading lambdas at the chosen reduct for each n. Three initial steps lead from D W to W W. Thus every type of W is an impossible input for D. In particular this excludes `Q005.otherShared` and `Q013.family`, two types shared by the operands in the published example. It removes the strong-normalization premise from this particular Q013 exclusion.

Evidence: `reductBound`, `pairPrefix`, `tripleToPair`, `rejectsWitnessDomain` and `sharedDomainControls` in [the Lean module](../../../formal/Problem5/Work/Q028PrefixObstruction.lean). Run `cd formal && lake build Problem5.Work.Q028PrefixObstruction`. Neither D nor W has a positive derivation here. The original candidate still requires a proof covering every potential domain. Test whether a finite positive client forces an input with this property, or whether every such client has an escape typing.
