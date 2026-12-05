# The selected binder in a closed normal supplier

Q080, issue #82. The first obligation is a semantic one. If a value recurs after a positive number of output steps, every later output of it can return to it along outputs. An input of that repeated value therefore cannot reach any of those later outputs using only outputs. The next obligation is to identify these paths in the literal lambda prefix and the final variable-headed application.

## Semantic checkpoint

Base `99ab04adfb9643b89804114a9d5b0502ac0b14de` includes the coordinator's public hole laws. Write Rᵢ = rightⁱ(R) for i successive output projections of the stream value R. If j<k, Rⱼ = arrow(a,b), and rightᵐ(a) = Rₖ, then Rᵢ ≠ Rⱼ for **every** i≠j. This includes i past the body and m=0. No finite graph or term realization assumption enters this implication.

An equality at distinct positions makes Rⱼ periodic with positive period p. From each point t outputs later, take t·p−t more outputs to return to Rⱼ. The input of Rⱼ reaches Rₖ in m outputs and can therefore return to Rⱼ. That gives a cycle with one input. The stream model rules it out by `Q062LowLabels.noOutputReturn`. This does not exclude equalities between two positions that both differ from j. [Semantic proof](../../../../formal/Problem5/Work/Q080NormalTelescope.lean)
