# A generic identity demand at every input forces every type

Write □A for ∀Z:*.A with fresh Z. The translation T leaves variables fixed, commutes with type abstraction, application and universals, and translates A→B to □T(A)→□T(B). In **every** Curry Fω derivation Γ ⊢ m:A, replace each declaration Y by □T(Y). Lean checks a derivation of the unchanged m at T(A), including arbitrary higher constructor kinds and conversion. To box a term, weaken its kind context and generalize. To open it, instantiate the unused variable at bottom. Lifted renamings commute with each box.

Consider any closed H which accepts the literal I=λx.x. Start from one actual common input Y. The transformed result provides a common input □T(Y) at which *every* variable arrow has universally headed endpoints, up to conversion. The variable at this new input cannot have the generic identity type P=∀X.X→X: opening P would give a fresh rigid endpoint. The same I is still typed at the input. Thus a failed attempt to give the variable P cannot by itself reject that particular typing.

There is a sharper result about the **whole operator**. To say H forces T means that for every closed target arrow H:Y→Z, a variable declared at Y can have T. Then the following are equivalent, for every raw H:

1. H forces P.
2. H forces ⊥=∀X.X.
3. H forces every closed proper type.

For (1)⇒(3) inspect any putative input of H. If its normalized type ends in an arrow after the leading universals, padding gives a second actual input for H whose variable cannot have P. The remaining normalized inputs are exactly the universal domains already classified by Q025. Those supply every proper type. Conversely ⊥ specializes to P. This proof includes a target-untypable H vacuously; the research challenge is a concrete target-typable positive operator satisfying the condition.

Consequently, an H which forces P cannot accept any closed operand reducing to a lambda. This needs only the previously checked construction excluding bottom for such an operand; it does not assume normalization of all untyped terms. For a closed H whose literal H I has a positive type, forcing P alone is now a sufficient separation condition. No operator realizing those premises is exhibited.

Run `lake build Problem5.Work.Q065VacuousPadding` and `lake env leanchecker Problem5.Work.Q065VacuousPadding` from `formal/`. [Lean proof](../../../formal/Problem5/Work/Q065VacuousPadding.lean) · [Shared declarations for I](../Q017/common-arrows/attempt.md) · [Issue #66](https://github.com/mhenglein/positive-recursive-types/issues/66)
