# One Fω declaration for a closed normal supplier

**Question.** Can the same literal normal supplier accept independently chosen argument ranks at repeated call sites? Yes. The type below works for every closed β-normal supplier. This result concerns Curry Fω typing on the original term and requires no positive source typing.

Q068 / [issue #69](https://github.com/mhenglein/positive-recursive-types/issues/69). Obstruction track, 5 December 2026. Base `c248c688e3c44421f92b3531adcd66bc1e841b6e`.

## Exact judgment

Write the literal term as λz₁…zₖ.zⱼ Q₁…Qₘ. All occurrences of zᵢ in the Qs remain available, including beneath more binders. Choose D at least the maximum number of arguments applied to any variable head anywhere in the body. The syntax computes this bound as `maxSpine`. In the formulas below indices follow binder names. The code uses de Bruijn order, so the last binder has index zero.

Let prefix₀(T) = T and prefixₙ₊₁(T) = ∀A.A→prefixₙ(T), with A fresh for T. Define Kₙ(F) = ∀R.prefixₙ(F R) for a constructor F of kind *→*. Then in any kind context, with empty term context, the supplier has the type

    ∀F₁ … Fₖ. K_D(F₁) → … → K_D(Fₖ) → K_{D−m}(Fⱼ).

All k constructors are independently bound before the first term-argument arrow. `supplierScheme` accepts any sufficient D. `everyClosedNormal` obtains the lambda prefix and the finite bound directly from a closed normal term. The cases m=0 and D=0 are included. [Declarations and proofs](../../../../formal/Problem5/Work/Q068NormalSupplier.lean)

## Proof

To apply a value of Kₙ₊₁(F), open its result binder at fresh R, lift the actual argument into that kind context, and instantiate the first prefix slot at the argument's own type. Application and generalization return Kₙ(F) on the same raw application.

Induct through the normal body. A head variable begins with D slots. Each application spends one, so its remaining slots have the original head's constructor as suffix. The bound covers every argument subterm, not just the returned head. A nested lambda introduces its own binder at ∀A.A. That declaration can supply any required package for this local variable; the lambda itself receives its actual arrow type. This uses a bound variable of bottom type and assumes no closed inhabitant of bottom. Finally abstract the term parameters in their original order and quantify the k independent unary constructors. Capacities remain finite even when a variable is duplicated.

## Specializing a shared declaration

Let Pₙ = ∀R.prefixₙ(R), the ordinary package in Q048. An actual argument at Pᵣ can be promoted to any larger Pₛ by specializing its fresh result at prefixₛ₋ᵣ(R). Choose Fᵢ(R) = prefix_{max(rᵢ−D,0)}(R) independently. Constructor β-conversion identifies K_D(Fᵢ) with P_{max(D,rᵢ)}. The application of all k arguments then returns

    P_{(D−m) + max(rⱼ−D,0)}.

`specialize` works for arbitrary well-kinded unary constructors. `applyPackages` gives the displayed rule for arbitrary actual ranks and arbitrary raw operators already carrying the scheme. Thus a single bound operator can specialize afresh at every occurrence. Lower and higher ranks may occur in the same call. [Use rules](../../../../formal/Problem5/Work/Q068NormalSupplierUse.lean)

The closed control uses S = λx y.x (λz.z y) (y x). Its literal arguments include an abstraction and a neutral application using both outer binders. Write t₀=a and tₙ₊₁=(s tₙ) c. For all n,p,q the unchanged client λa c.(λs.tₙ) S has type P_{2+2n+p} → P_q → P_{2+p}. The same s occurs n times; its first input rank drops by two at every call and the second rank is independent. At n=0 the application supplying S is still present. [Repeated calls and closed control](../../../../formal/Problem5/Work/Q068NormalSupplierCalls.lean)

## Limits and next question

The open `normalBody` lemma takes a precise context hypothesis: each in-scope variable must itself be typable at its assigned package. This hypothesis already fails for y:α in the fixed context α:*. The checked `rigidCapture` excludes every Kₙ(F) at y when n≥1. An open supplier recovered from a positive two-conflict term may have captured variables with fixed declarations that fail this hypothesis. The scheme also describes a package result. An arbitrary enclosing client may need an exact different result type after contraction. These obligations remain open for #69. Can the selected-redex construction supply the required declarations for captured variables and give its consumer an admissible result on the same subject?

From `formal/`, build and run `lake env leanchecker` on `Problem5.Work.Q068NormalSupplier`, `Problem5.Work.Q068NormalSupplierUse` and `Problem5.Work.Q068NormalSupplierCalls`. The pinned issue handoff records the actual verification.
