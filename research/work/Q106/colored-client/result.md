# Distinct base types in a joint push and peel client

Let W be any closed term with an ordinary simple typing (oᵢ→oⱼ)→(oₘ→oₙ)→τ. Write K=λr y.r, Lₐ=λr.r a and S(W)=λa.W K Lₐ. If any two of the four atom names differ, S(W) has both a positive typing and a Curry Fω typing. The term and all its applications stay as written. The result type τ and the order of the binders inside W are arbitrary. [Lean proof](../../../../formal/Problem5/Work/Q106ColoredClient.lean)

## Interpreting an ordinary derivation

Choose for each base symbol i a finite kind kᵢ and a closed constructor Pᵢ:kᵢ→*. Interpret oᵢ at index x by Pᵢ x. The index kind for an arrow is the arrow of its two index kinds. Interpret a source arrow A→B at f by ∀X:k(A). ⟦A⟧X→⟦B⟧(f X). At a lambda the proof binds a fresh constructor index. At an application it instantiates the function at the argument’s index. Every lookup of the same bound term variable uses the same declared type. Induction proves this for any closed W under any target kind and term environments. See `indexedClosed`.

The full program needs two edges, from i to j for K and from m to n for Lₐ. Each edge has an independent index map and operates on the same vertex family at each incident use. For any realization, `targetOfGraph` builds a derivation for S(W) at D→Z, for some Z, with D=∀A.A→A. On the source side, forgetting the differences between the four symbols supplies the ordinary hypothesis of the existing positive proof.

## The two edges

Write H(X)=D→X. A stack family at height h is X↦Hʰ(X). A capped family at height h is X↦∀Y.Hʰ(Y).

- If m differs from n, give m stack height one and every other vertex height zero. Peel consumes one layer. Push can cross any pair of these heights.
- If peel is a loop and i differs from j, give j capped height one and every other vertex capped height zero. The extra layer admits push, and the quantified tail admits the peel loop.
- For two loops on different vertices, use a stack of height zero at the push vertex and a cap of height zero at the peel vertex.
- For both loops on one vertex, C130 rules out every choice of one closed family and two total index maps, at every finite kind.

These cases prove `twoEdgeCriterion` in both directions. Only the sufficient direction is needed to type an actual program. `forcesCoincidence` gives the converse restriction on a separator candidate: every ordinary typing at this interface must equate all four symbols. The proof does not infer that an actual term forces every instance of its two edge actions. In particular, failure of this uniform construction leaves other Fω typings available.

To replay the proof, run `cd formal`, then `lake build Problem5.Work.Q106ColoredClient` and `lake env leanchecker Problem5.Work.Q106ColoredClient`. The remaining program case has equal roles in every such ordinary derivation. Its shared term variables may still admit a finite set of compatible instances.
