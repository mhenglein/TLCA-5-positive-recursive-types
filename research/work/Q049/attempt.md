# A cycle of K typings is impossible at every kind

Q049, issue #51, coordinator, 5 December 2026. Base `a1acff0`.

K is the literal λx.λz.x. In the source let R=μX.(o→X). Given x:R, λz.x has type o→R, and a single positive fold gives R. Thus K:R→R. The target statement is stronger than failure at this particular R. Fix any kind context. There are no types A₀,…,Aₙ=A₀ with n>0 and typings K:Aᵢ→Aᵢ₊₁. The separate typings of K can have different term environments. Arbitrarily long paths with different end types do exist.

The proof starts with a fresh variable x:A₀. A source of closed terms at A₀ is unnecessary. K is closed, so its typing at each arrow can be transferred into the context containing x. One target β step turns K u into a fresh lambda around u, increasing the literal number of leading lambdas by one. Iterating a cycle of n arrows therefore gives unboundedly many leading lambdas at A₀. The normalization and generation theorems of Q020/Q023 bound that number for every fixed proper Fω type across all environments. The contradiction excludes cycles of every finite length. Separately, the arrow towers with one extra argument at each step give concrete paths of all finite lengths.

The source and target both type 22K. Its positive derivation uses K at the stream endomorphism. Its target typing can assign K an arrow between different types. A source cycle alone therefore cannot exclude Fω. [Lean proof and controls](../../../formal/Problem5/Work/Q049KCycle.lean) · [Consumer obligation](../../questions/Q050.md)
