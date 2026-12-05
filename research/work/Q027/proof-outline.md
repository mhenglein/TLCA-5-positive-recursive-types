# Proof outline for a fixed normal-form test

Master thread, Q027, #29. Baseline `7a5891a`. Exploratory outline.

For a raw term M, encode a variable as itself, a lambda as `l (λx. encode body)`, and an application as `(a (encode f)) (encode u)`. Shift the two marker indices under binders. Apply the encoding to `(λu.I) M` and abstract both markers. Each application in the resulting term has a neutral head. With both markers at P = ∀X.X→X, inserting a marker preserves the assigned type in both directions. Strip the two prescribed binders using arrow generation, then recover the argument typing. The forward direction closes a typing of M and marks its derivation. Try the merged-marker case too.

An independent ordinary derivation gives the two markers types `(C→C)→C` and `C→C→C`. All represented terms then have type C. Compare a passing input with the unbounded-prefix control in #30. A failure at the prescribed judgment only proves Problem 5 if the original input also has a positive recursive typing.
