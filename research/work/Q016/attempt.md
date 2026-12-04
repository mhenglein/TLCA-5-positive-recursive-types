# Q016 attempt · Abstract every recursive conversion

Fourth-pass coordinator. Started 4 December 2026 at `63a165756cb2e222d7251ff9629bfb9038d3614f`. Completed reduction, full separation unknown. [Issue #18](https://github.com/mhenglein/positive-recursive-types/issues/18)

## Exact question

Can every positive separator be replaced by one whose only final argument is λx.x, with a separately Fω-typable closed function? If there is just one recursive body, how many copies of λx.x suffice?

## Assumptions and method

Work with the two specified typings of literal unannotated terms. Abstract a finite list of marked conversions as ordinary function parameters. The same signature can occur under binders and on independent branches. Use β subject reduction in the direction from a fully applied client to its erased term. Read the [construction and converse](proof.md).

## Result and checks

`identityBoundary` and `identityDomain` reduce the full question to a fixed right argument and a closed common-domain test. `directionalBoundary` chooses the final positive direction in advance. `oneBodyBoundary` reduces one-body separation to H I I, with a typable first application in either order. These statements take the named subject-reduction premise. The reduction back to the source (`recoverSource`) and the typing of H I (`firstIdentity`) are unconditional.

Run `(cd formal && lake build Problem5.Work.Q016Identity)` and the integrated `python3.11 scripts/check_formal.py`. The [fourth review](../../../reviews/fourth-parallel-pass.md) records independent readback and the combined run.

## Limits and next question

The construction restricts the syntactic search and the proof obligation. It supplies neither a counterexample nor a typing of every last application. A candidate can accept the polymorphic identity even when each possible input admits only finitely many Church numerals. Which closed types of I can the operator actually accept? [Issue #19](https://github.com/mhenglein/positive-recursive-types/issues/19)
