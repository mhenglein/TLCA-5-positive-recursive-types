# Follow the original supplier to its final variable

**Completed 6 December 2026.** Coordinator on [issue #86](https://github.com/mhenglein/positive-recursive-types/issues/86), base `8221849d0531bfbd4d6f2d6b7040029dd9462171`. [Initial outline](proof-outline.md) · [Formal statement](../../../claims/C104.md)

## Question and result

An arbitrary closed supplier W may have redexes along the path through its functions and lambda bodies. Under the positive two-head, outer-selection and link premises of C104, its terminal variable is always bound at a lambda with no arguments waiting. Exactly one such lambda binds a selected input.

## Proof and evidence

The function `binding` follows literal de Bruijn binding. When it returns through a lambda, it resolves index zero to that binder and decrements a larger outside index. It separately records whether an argument was waiting. The proof of `terminal` uses variable lookup, the closed scope of W and the quietness theorem for supplied binders. It identifies the actual binder despite possible identifications of vertices in M's graph.

At a point with k arguments pending, p lambdas recorded, and local semantic value v, following k outputs of v gives the same value as following p outputs from W's root. An application adds one pending arrow. A lambda either cancels one pending arrow or adds one to p. Consequently the value at each recorded lambda is exactly its indexed output from the root, and the terminal variable reaches the final output after all its pending calls.

If another recorded input were selected, its lambda and the lambda binding the terminal variable would be distinct conflict heads by the positive output-period obstruction in C095. Their producers both lie inside W and survive the cut at the outer lambda. That outer lambda would give a third conflict. [Checked module](../../../../formal/Problem5/Work/Q084SupplierSpine.lean)

From the root run `python3 -E -B research/work/Q084/supplier-spine/controls.py`. From `formal/` run `lake build Problem5.Work.Q084SupplierSpine` and `lake env leanchecker Problem5.Work.Q084SupplierSpine`. The examples identify raw binders by position and compare their selected classes in the whole client's quotient. They include a third-conflict boundary at I I. The theorem itself covers every finite W meeting the hypotheses.

## Remaining question

Carry a single proper System F scheme through all these actual applications, with the selected position as its distinguished parameter. [Q085](../../../questions/Q085.md)
