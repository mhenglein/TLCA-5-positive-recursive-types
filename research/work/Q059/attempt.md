# Folding a finite arrow prefix into a constructor index

Set C₀=R=μX.o→X and Cₙ₊₁=D→Cₙ. The source type D is arbitrary, including higher-order and recursive types. The same D appears at each position. Write E_C(f) for the Q012 realization of index f at source type C.

For every n, `shortenConversion` converts E_{Cₙ₊₁}(f) to E_{Cₙ}(shortenₙ(f)). At zero, the index stores the entire old realized type because E_R(X) reduces to X. At a successor, abstract a fresh index j for D, apply f to j, and shorten recursively. Open both indexed arrows; their domains agree and the induction hypothesis converts the results. The proof uses constructor β, with no constructor η rule.

Give K the action λf.λj.shortenₙ(f) on Cₙ₊₁. In the body of λx z.x, use the conversion on x to produce the shortened result. Abstract z and x with Q012's introduction lemma. For a closed fold-only H:(Cₙ₊₁→Cₙ₊₁)→τ, specialize its indexed arrow at this action. This gives one explicit domain at each depth, shared by every H at that depth. `everyDepth` includes n=0 by Q053. Both the term H and the literal application H K are preserved.

The control H=λp x z.(p x) z uses the result of p as a function. The simple judgment H:(i→i)→τ is impossible for every atom i and result τ. Its actual positive derivation uses k:R→R with an unfold, and it also has a fold-only derivation at the different input (o→R)→(o→R). Lean types H K on both sides. For general n the theorem assumes H's specified fold-only judgment, and asserts a target typing. Source typing of K at every displayed Cₙ→Cₙ is not required. No rule converts underneath a source arrow by fiat.

Reproduce from `formal/` with `lake build Problem5.Work.Q059PrefixClients` and `lake env leanchecker Problem5.Work.Q059PrefixClients`. [Lean proof](../../../formal/Problem5/Work/Q059PrefixClients.lean) · [Existing fold-only translation](../../../formal/Problem5/Work/Q012.lean) · [Parent common-domain question](../../questions/Q053.md)
