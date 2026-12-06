# Exact directional test for the fixed type map

**Completed 6 December 2026.** Coordinator on [issue #88](https://github.com/mhenglein/positive-recursive-types/issues/88). Starting merge `f2f530914dfb23e00d4d7a4644c48b1098b10ebe` includes the canonical-forcing branch `62f86cb`. [Outline](proof-outline.md) · [Claim C105](../../../claims/C105.md)

The fixed map E sends μ-headed types and atoms to B = ∀X.X. The previous sufficient condition required equal endpoint images at each source operation. It misses every unfold to an arrow, although x:B directly instantiates to that arrow. The direction of the source operation resolves this issue.

For a fold with unfolded image A→C, start from any typing of I:(A→C)→B. The closed term I permits restriction to an empty term environment. Exact lambda inversion produces x:B under x:A→C. Instantiate B at C and abstract x. C034 excludes the resulting I:(A→C)→C in arbitrary kind contexts. This proves necessity without bounding target derivations or constructor kinds. The success proof casts an arbitrary term without changing its syntax. Induction on the source's marked derivation then gives a strict System F typing of the original term.

The unbounded result is checked directly by Lean. The module's `directionControls` checks the two directions of μX.(o→X) and a nested μ. In `rejectedSlotControl`, the canonical term with h=I and one feed has an ordinary source certificate taking the bad stream-fold slot as its very result. Its literal slot at the fixed type is impossible. The original term still types at ∀X.X→X. The twelve graph runs from C102 also include the graph for this h and feed length, where a disjoint interior link survives.

From `formal/`, run `lake build Problem5.Work.Q086DirectionalSlots`, `lake env leanchecker Problem5.Work.Q086DirectionalSlots` and `lake env leanchecker Problem5.Work.Q005CanonicalForcing`. Links to full-project reproduction belong in the issue handoffs.

The result classifies a prescribed interpretation and holds for each original positive certificate. To prove separation one must still exclude every Fω typing of the same raw term. [Open all-assignment question](../../../questions/Q022.md)
