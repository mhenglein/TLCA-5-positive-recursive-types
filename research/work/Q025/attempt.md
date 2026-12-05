# Q025 attempt · All-output identity inputs

Coordinator. Base `2582496dab7df447ff1fffaae7377e5bd6fae67c`. [Issue #27](https://github.com/mhenglein/positive-recursive-types/issues/27).

**Question.** Can one closed input U of I yield every closed, well-kinded output V? This is a property of the identity's *inner* arrow U→V. It should not be confused with typing I at U itself.

**Result.** `bottomTest` turns the universal question into the single output ⊥. `universalDomains` then reads it off any constructor-normal representative of U at all finite kinds. The choice of normal representative requires no separate kind certificate. `normalKind` proves kind preservation along parallel reduction and then uses confluence to cover raw expansion on either side of the conversion.

- At ∀F:*→*.∀X:*.F X the test succeeds. Instantiating F with the constant function λY.⊥ discards its type argument. The resulting ⊥ specializes to any requested V.
- At ∀X:*.X→X the test fails. An arrow under leading universals stays in that family at every variable typing, even through arbitrary constructor conversion.
- `lambdaOperandExcludesBottom` gives a candidate test without normalization. If M:U and M reduces to λx.b, then I cannot have type U→⊥. Otherwise apply I to λx.b. Same-type subject reduction would type λx.b at ⊥, whose right arrow spine has length zero.

Run `(cd formal && lake build Problem5.Work.Q025UniversalDomains)`. The [Lean module](../../../formal/Problem5/Work/Q025UniversalDomains.lean) checks both controls. [Ordinary proof](proof-outline.md) · [Simultaneous matching at one arrow](../Q021/attempt.md)

**Remaining obligation.** The universal-output classification does not exclude every viable U→V for a particular positive operator. A separator needs to rule out all its common domains with I.
