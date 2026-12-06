# Direction decides which identity slots work under arrow erasure

Coordinator on [issue #88](https://github.com/mhenglein/positive-recursive-types/issues/88). Start at the merged candidate `f2f530914dfb23e00d4d7a4644c48b1098b10ebe`. Write E for the fixed erasure of arrows and B = ∀X.X for the image of each atom or μ-headed type.

1. An unfold takes a term typed B to a proper target type by universal elimination on that same raw term. A fold whose unfolded form is not arrow-headed has image B on both sides. Apply these two operations directly at each node of the original marked source derivation.
2. At a remaining fold take its unfolded image A→C. A supposed I : (A→C)→B would give x:B from x:A→C by exact lambda inversion. Instantiate B at C, abstract x, and contradict the checked I : (A→C)→C exclusion. Check arbitrary kind contexts. A term context is removable because I is closed.
3. This gives an iff for each slot at the fixed interface, a strict result for each wholly admissible telescope, and a necessary fold in every source derivation certificate of a separator. Independently check opposite directions of the same valid stream and a nested μ whose single unfolding remains μ-headed. Rejected interfaces leave other Fω typings of the raw term open.
