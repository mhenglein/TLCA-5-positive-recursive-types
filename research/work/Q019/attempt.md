# Q019 attempt · Fix the result as well as the input types

Fourth-pass coordinator, 5 December 2026. Base `9f5859ab7045066e0504a2bd4c2bf9bdc9f4ccfd`. Completed mathematical reduction. General separation remains open.

## Exact question and assumptions

Given the [Q016 closed conversion client](../Q016/proof.md), can an agent certify a separator by refuting one prescribed judgment in empty Fω contexts? P denotes the literal polymorphic identity type ∀X:*.X→X. Restrict the test syntax to the saturated marking constructed from the source derivation.

## Method and result

At stage n the first n marked parameters are present. Add the next marker at precisely its original positions. A new call at type A uses z specialized to A, so the same closed declaration P works under arbitrary nested term or constructor binders and in both branches of applications. Q012 already proves this single-marker transport. The new induction replays it once for each color while keeping all earlier variables in place. Replay even works when different source bodies and directions share a marker.

After replay, (λu.I) times the marked body has type P, since the body already has a typing. Abstract every marker at P. This proves `testOfTarget` and `separationOfFailedTest` **without** any subject-reduction hypothesis. For the converse, apply the markers to I at P. The Q016 finite β sequence stops at the application (λu.I) to the erased body. Application generation gives that operand a typing. Reducing one step further would lose the needed evidence. In fact every test of the same arity has the identical one-step reduct λz₁…zₙ.I if the result eraser contracts first. Lean checks this separately in `eraseTest`. A test based solely on this normal form cannot distinguish a failure.

`fixedTypeCriterion` gives the full one-marker equivalence. `oneBodyFixed` gives an ordinary typing of the two-marker test alongside the exact Fω judgment P→P→P. The ordinary typing uses independent source signatures, with either direction first. [Lean module](../../../formal/Problem5/Work/Q019FixedType.lean)

## Reproduction and limits

Run `(cd formal && lake build Problem5.Work.Q019FixedType)` and `python3.11 scripts/check_formal.py` after integration. Scope includes repeated, unused, merged and nested markers and arbitrary target kind order. A prescribed type at an arbitrary unrelated simply typed term gives no source separation. The next proof must build a legal source client whose particular marked judgment fails, or construct those judgments for every client. [Fourth integration review](../../../reviews/fourth-parallel-pass.md)
