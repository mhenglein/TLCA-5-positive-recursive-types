# One fixed target type for the complete source

Fourth-pass coordinator, 5 December 2026. Base `9f5859ab7045066e0504a2bd4c2bf9bdc9f4ccfd`. Q019, [issue #21](https://github.com/mhenglein/positive-recursive-types/issues/21).

## Exact input and conclusion

Take any closed, positively typed conversion client c from Q016. Replace each saturated call by an application of the marker allocated to it. Give every marker the single type P = ∀X:*.X→X. Insert the marked body as the argument of λu.I, and abstract the markers. The predicted test for a single shared marker uses the one closed judgment ⊢ T:P→P. The two separate markers use ⊢ T:P→P→P and can preserve a simply typed head.

## Construction and obligations

Replay any target typing of the erased subject, adding markers one at a time. A marker specializes at the exact type of its argument, including under constructor generalization and inside other marked calls. Restrict an arbitrary starting context to a closed judgment before adding markers. Discard the result *after typing its operand* to fix the final type to P. Conversely apply I at every P input, contract the administrative β steps while keeping the discard application, and recover the argument typing by application generation. Arbitrary kind order, zero markers where permitted, repeated or merged slots, unused binders, and nested marks must all be covered. Read out whether each implication requires subject reduction. The construction applies only to these marked tests; the whole question still requires deciding one side of the fixed judgment.

## Proved statements

All the obligations above hold. In `replay`, the new marker has position depth+n and type P. Previously painted calls and every original binder keep their indices. Generalization preserves the closed type P. The one-marker test uses the same variable for every signature; it need not have a simple source assignment at that single variable. With one recursive body and separate markers, the simple arrow typing of the closed test is also checked by `oneBodyFixed`.

An unrestricted positive separator is first closed by abstraction. The final criterion quantifies only over closed positive client derivations and tests the identical closed target type P→P each time. Failure of this judgment certifies the **erased client** as the separating subject, even without assuming Fω subject reduction. The converse uses preservation only on the Q016 administrative reduction. [Declarations](../../../formal/Problem5/Work/Q019FixedType.lean) · [Attempt](attempt.md)

The [integrated fixedTest and fixedOneBody theorems](../../../formal/Problem5/Work/SeparationCriteria.lean) use the local proof of full Fω preservation and expose no subject-reduction premise.
