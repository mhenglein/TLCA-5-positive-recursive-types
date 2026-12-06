# A finite graph test for the walk bounds

For a finite list covering every vertex, the walk bounds in C132 hold exactly when no closed walk of positive total weight can reach a closed walk of negative total weight. A path of length zero is allowed. The list may contain duplicates. Edges can be shared and may carry either operation in either direction. [`finiteCriterion` and `finiteRealizable`](../../../../formal/Problem5/Work/Q105FiniteWalks.lean)

If a walk repeats a vertex, cut at its next occurrence. When every reachable closed walk has nonnegative weight, deleting that segment yields a trace of no greater weight. The remaining list of edge sources has no repetitions and has length bounded by the number of listed vertices. This bounds the future loss. To bound past gain, reverse the edges and exchange the operation labels, negating the walk weight. For the converse, repeat the negative closed walk to defeat any future-loss bound at its start. Repeating the positive closed walk and then taking the connecting path defeats any past-gain bound there.

The finite graph construction now applies using the signed-cycle condition directly, with all steps checked in Lean. The necessity of the same condition for arbitrary proposed Fω families still needs a typing argument. [Shared families](../graph-families/result.md) · [Question](../../../questions/Q105.md)

From `formal/` run `lake build Problem5.Work.Q105FiniteWalks` and `lake env leanchecker Problem5.Work.Q105FiniteWalks`.

The arbitrary-family necessity was subsequently proved. [Final equivalences](../../../../formal/Problem5/Work/Q105FiniteClassification.lean)
