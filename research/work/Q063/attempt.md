# Normal clients of iterated stream suppliers

Q063, same-term translation. Completed 5 December 2026 on base `8c607b5450f8080c05523b4d1e3b9f8d5f573dad`. [Issue #63](https://github.com/mhenglein/positive-recursive-types/issues/63)

## Exact question and result

**Proved for every pair of natural numbers.** Let D be an ordinary simple type, R = μX.D→X, and H a closed β-normal pure term with a full positive typing at (R→R)→a. Write num(n) = λs x.sⁿ x, K = λx z.x and Uₘₙ = (num(m) num(n)) K. Then the literal application H Uₘₙ has positive type a and an Fω type T. Either direction of recursive conversion may occur in H's derivation. Other valid recursive types and any number of uses of the parameter are allowed.

The shared target input is explicit. Interpret an atom by B = ∀X.X and an arrow by E(A→C) = E(A)→E(C). For a natural r, write Sᵣ(D) = ∀X.X→E(D)ʳ→X, where the superscript means r successive curried inputs. Set r = nᵐ. H has type Sᵣ(D)→T in the proper-type rules of Curry System F. Uₘₙ has type Sᵣ(D) in Fω. The type T is a closed proper type and may depend on the client and offset. At r=0 the scheme is ∀X.X→X. At m=n=0 the offset is 1.

## Method and evidence

Q057's normal-term argument now admits a shared declaration that sends arbitrarily long towers of E(D) inputs to towers at least as long. Each Sᵣ has that property. Q010 types the literal numeral application at constructor kind. Here its type parameter is instantiated at λX.E(D)→X. Application at the resulting common input gives the theorem without reducing the term. The source proof uses the native one-stream judgment and folds only inside K. [Rule-level proof outline](proof-outline.md) · [Q063 declarations](../../../formal/Problem5/Work/Q063IteratedSupplier.lean) · [Q057 interpreter](../../../formal/Problem5/Work/Q057SimpleStream.lean)

The controls cover I 22K with the exact result S₄(D), the observer (λk x z.(k x) z) 22K, and Q057's higher-order client at D=(o→o)→o. The latter uses fold and unfold and applies a stream element to a function. Under ordinary System F subject reduction and the published System F exclusion of 22K, I 22K has no System F type because its root contracts to 22K. The Lean conclusions for the full applications are in Fω. [Published control, page 1](../../../sources/originals/TLCA5.pdf)

## Limits and next question

The common-input proof requires the specified positive type and β-normality of H. The operand Uₘₙ is unreduced. Its exact typing uses a higher-kinded constructor assignment. The full one-stream inclusion and TLCA Problem 5 remain open. A next question is whether an arbitrary closed one-stream supplier at R→R admits a single proper scheme that acts on the towers used by a normal client. The constructor proof here establishes this for numeral pairs alone.
