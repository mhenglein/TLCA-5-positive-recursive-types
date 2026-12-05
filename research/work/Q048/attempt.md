# Packaging the common input type

Q048, issue #50, coordinator, 5 December 2026. Base `a1acff0`.

Start with a Q043 coloring, selected result and compatible target declarations. Define Prefix₀(T)=T. Prefixₙ₊₁(T) adds ∀X.X→ around Prefixₙ(T), shifting its free variables under X. Let Pₙ=∀R.Prefixₙ(R). For every n at least the computable head demand of the expression, the very same expression has Pₙ. Every finite family shares one such Pₙ. The proof uses proper-type polymorphism throughout.

The variable case specializes its bottom declaration to any proper prefix. A selected lambda extends the context by a fresh proper variable and uses the induction hypothesis on its selected body. An application specializes its function at its actual argument type and returns the rest of the requested prefix. The term is then generalized once over a fresh tail. Opening Pₙ at Uₘ₋ₙ recovers Uₘ for m≥n. A *single binder* can repeat this operation, choosing a different tail for each occurrence.

The literal closed control is λy h x.(λp.h (p x) ((p x) x)) (λa.y). One declaration for p supplies U₁ on the left and U₂ on the right. Its argument captures y, and both uses are in the same lambda body. Run `lake build Problem5.Work.Q048OpenTails` and `lake env leanchecker Problem5.Work.Q048OpenTails` from `formal/`. The theorem covers the supplied admissible arguments and subsequent demands at or above their threshold. A consumer at the unique conflicting source type may still require a smaller or recursive input. [Lean synthesis and control](../../../formal/Problem5/Work/Q048OpenTails.lean) · [One conflicting input](../../questions/Q045.md)
