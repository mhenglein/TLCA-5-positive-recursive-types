# Q026 proof outline · Rigid-head case

1. Use `literalArrowElim` to reduce the literal identity at an arrow whose output is itself an arrow to an `Elim` path for the declared variable.
2. Induct on the finite `Elim` derivation. Conversion composes with the induction hypothesis. Instantiation has a preceding path ending at a universal. The induction hypothesis then contradicts the rigid-input predicate.
3. Build the converse by the zero-length `Elim.base` path followed by a single constructor conversion.
4. For the indexed selector family, open its three universal binders. The remaining domain is a variable application in β-normal form. `normalAllView` proves its `NoUniversal` predicate, while `normalArrView` rejects the conversion required by `rigidMatch`.

The full telescope theorem must add a dependent list of constructor witnesses and handle a bound variable head whose substitutions can expose more universals. This milestone isolates the rigid branch needed by the current candidate search.
