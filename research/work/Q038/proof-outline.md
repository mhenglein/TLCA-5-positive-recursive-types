# Q038 proof outline

1. Interpret a source type variable by an arbitrary predicate on infinite input/output paths. Define the arrow by complementation along an input and ordinary evaluation along an output. Recover both children by prefixing a single edge.
2. Take the intersection of all pre-fixed predicates for a recursive type. Prove monotonicity in positive occurrences and antitonicity in negative occurrences, including under inner recursive binders. Prove the unfolding equation by capture-avoiding substitution.
3. From the exact source derivation construct predicate values for the literal lambda and application constraints. Fold and unfold use the same semantic value.
4. Invert this assignment for the literal Q037 application to K, aiming to derive a value equal to its own arrow input. Test the positive control independently. State precisely which steps of signed graph construction are certified.
