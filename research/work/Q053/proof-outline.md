# A constructor interpretation of an ordinary client

Translate the shape of each simple type into an Fω kind. An index F at an arrow shape is realized by a term with type ∀X. R₁(X)→R₂(F X). Prove renaming, substitution, well-kinding and conversion for the interpretation by induction on the simple type.

Induct on an ordinary typing derivation, producing a well-kinded index and a typing of its literal subject. The application case instantiates the function at the argument index. The lambda case generalizes over a fresh constructor variable for the argument and abstracts the term argument at the realized type. Extend the environments using weakening; use constructor β conversion only.

Apply the result to an operator H at (o→o)→τ with an atomic carrier. Take the function index X ↦ D→X. Its realizer K=λx.λz.x has type ∀X.X→D→X. β-convert the resulting arrow to the interpretation at that index. The hypothetical cyclic input would reject this very K, which gives an explicit counterexample input for H. Check the quantifiers on every cross-issue implication. Test arbitrary numeral application trees by induction on their literal structure. Try extending the theorem to positive clients that treat the stream as an opaque carrier.
