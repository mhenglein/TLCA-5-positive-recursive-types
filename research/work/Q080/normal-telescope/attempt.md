# The selected binder in a closed normal supplier

Q080, issue #82. The first obligation is a semantic one. If a value recurs after a positive number of output steps, every later output of it can return to it along outputs. An input of that repeated value therefore cannot reach any of those later outputs using only outputs. The next obligation is to identify these paths in the literal lambda prefix and the final variable-headed application.

## Semantic checkpoint

Base `99ab04adfb9643b89804114a9d5b0502ac0b14de` includes the coordinator's public hole laws. Write Rᵢ = rightⁱ(R) for i successive output projections of the stream value R. If j<k, Rⱼ = arrow(a,b), and rightᵐ(a) = Rₖ, then Rᵢ ≠ Rⱼ for **every** i≠j. This includes i past the body and m=0. No finite graph or term realization assumption enters this implication.

An equality at distinct positions makes Rⱼ periodic with positive period p. From each point t outputs later, take t·p−t more outputs to return to Rⱼ. The input of Rⱼ reaches Rₖ in m outputs and can therefore return to Rⱼ. That gives a cycle with one input. The stream model rules it out by `Q062LowLabels.noOutputReturn`. This does not exclude equalities between two positions that both differ from j. [Semantic proof](../../../../formal/Problem5/Work/Q080NormalTelescope.lean)

## Literal statement and scope

Write W = λa₀…aₖ₋₁.b and M = C[(λx.client) W]. Binder positions i count from the outside starting at zero. Assume a closed positive typing for M, at most two conflicting classes in its least producer-only quotient, and selection of the literal operand W. Suppose b = aₕ U₁…Uₘ, where h is a leading binder position. Then the literal binder site for aᵢ belongs to a selected class **if and only if i=h**. In the Lean statement j is the body's de Bruijn index, so h=k−1−j. The arguments U₁,…,Uₘ may have any raw syntax. For a closed β-normal supplier with its maximal lambda prefix, normality and scope provide j and the variable-headed spine automatically.

Every leading lambda result is selected by propagation from W. A call selects its function class, and a variable lookup equates that class to the actual leading binder. When m=0, output propagation selects the body result directly. Every selected binder thus makes its own leading lambda result a conflicting class. The direct redex provides a conflicting class outside the prefix. Its argument and every arrow output differ from that direct head by `Q075RedexSites.missesRedex`.

Realize the literal quotient by stream values using `Q071Principal.realized` applied to the positive derivation. Each leading lambda output is the next semantic output. On the final application spine, every call also gives a genuine semantic arrow, even when its function class has no lambda producer. Following m outputs from the looked-up variable reaches the body's value. The semantic checkpoint therefore distinguishes its lambda result from the lambda result at every other position. A second selected binder would give three distinct conflict heads, contradicting the bound.

## Control and remaining obligation

The concrete pattern λa b.b (a b) selects a by its inner call and b by its outer call. It therefore needs at least three conflict heads when it is the selected operand in any closed positive context of the stated shape. This restriction concerns the surrounding graph. It leaves open simple typings of the supplier itself, and it gives no target typing for the general surrounding client.

The next question is how to type partial calls that have not yet reached the unique selected binder, while preserving bare uses and later calls. [Literal theorem and control](../../../../formal/Problem5/Work/Q080NormalTelescopeSyntax.lean)

The boundary m=0 is realized by K = λa b.a in every closed positive iterator λs.(λx.xⁿ⁺¹ s) K, for n≥0. Its exact two-head bound, positive typing, and selection of K come from Q074. Applying the new theorem shows that a is selected and b is unselected in each literal quotient. [Nonvacuous control](../../../../formal/Problem5/Work/Q080NormalTelescopeControl.lean)

The direct entry point `closedNormalSelection` takes an arbitrary closed β-normal W and extracts its maximal prefix. The lower-level `normalSelection` and `binderSelectedIff` accept a given prefix and are convenient when the caller already knows W's shape.

## Replay

From `formal/` run `lake build +Problem5.Work.Q080NormalTelescopeControl` and then `lake env leanchecker Problem5.Work.Q080NormalTelescope`, `lake env leanchecker Problem5.Work.Q080NormalTelescopeSyntax`, and `lake env leanchecker Problem5.Work.Q080NormalTelescopeControl`. From the repository root run `python3.11 scripts/check.py`. The pinned issue handoff reports the actual check results.
