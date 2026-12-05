# Preserve the raw term and test the generic input

Translate constructors homomorphically except for arrows. At A→B put a fresh vacuous quantifier on each translated endpoint. Box all term declarations too. Verify substitution under higher-kinded binders before translating conversion. A lambda then sees exactly the declared type required by its induction hypothesis. An application boxes its argument and opens its result.

Follow the normalized telescope of a closed possible input Y. If its last head is an arrow, both translated endpoints are universal and remain so under every variable specialization. Specializing at a fresh rigid variable rules out P. If its last head is not an arrow, the existing universal-domain classification makes its variable capable of supplying every proper type.
