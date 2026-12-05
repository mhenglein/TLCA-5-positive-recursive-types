# Q044 proof outline

Translation chat, 5 December 2026. Base `d5c21efad159e0b1bb703132c6c74b0acdddc549`. Work with Q043's literal variable, lambda and application judgments. Add the counts of the children at each application. Count one exception only when a selected lambda has a selected domain, and still require a selected output. Prove zero exceptions equivalent to Q043.Colored at identical labels and declarations.

In L V, the outer application selects L. Inside L the call k I selects k, the same binder that selection of L would require unselected. For the upper bound, color every normal operand lambda unselected, its bound variables selected and its neutral results selected. The unique exception then occurs at L. Combine the two bounds with Q031.fixedObserver, preserving the positive typing and unrestricted target exclusion. Test a typable and an untypable fixed-observer application. No graph identification or finite enumeration enters the proof.
