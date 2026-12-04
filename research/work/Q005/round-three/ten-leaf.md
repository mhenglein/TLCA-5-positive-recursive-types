# Typing the ten-leaf tree S(SS(SK)(S(KS)K)K)

**Result.** The nine-leaf child has the closed System F type ∀U V W.U→V→W→U. Its ten-leaf parent has type ∀U V W.(U→V)→U→W→U. All three quantifiers have kind *. Lean checks both judgments for the original pure terms. [childScheme and survivorScheme](../../../../formal/Problem5/Work/Q005Ten.lean)

## Literal terms

Use S = λf g x.f x (g x) and K = λu v.u. The exact tree at the supplied display string in the ten-leaf witness file was

    ["S", [[[["S", "S"], ["S", "K"]], [["S", ["K", "S"]], "K"]], "K"]]

Define L=(S S)(S K), Y=(S (K S)) K and T=(L Y) K. The witness is S T, and every occurrence of S and K in the checked terms is its literal lambda body. The search record had no successful binder marking for the subject. The following derivation is independent of the search.

## Direct proof for T and S T

1. For any proper A,C, L has the ordinary simple type (A→A→C)→A→C. Put R=A→A→C. At the simple instance S K:R→A→A, the ignored second input of K has type A→C. The second S of L has type R→(A→A)→A→C. The first S therefore takes that second S, takes S K, and returns a function at R→A→C. [duplicatorAt](../../../../formal/Problem5/Work/Q005Ten.lean)
2. Now set A=∀P Q.P→Q→P. Work under fresh U,V,W of kind * and set C=U→V→W→U. For the S inside K S assume f:U→A, g:A and x:U. Specializing g at U,W gives g x:W→U. Independently, specialize f x:A at W→U,V. This yields (f x)(g x):V→W→U. The literal inner S thus has type (U→A)→A→C. The specialization on the intermediate expression f x is sufficient; no type operators above kind * occur.
3. K S has type A→(U→A)→A→C by ignoring its first input. The other K in Y has type A→U→A. The ordinary S instance combining them yields Y:A→A→C. Hence L Y:A→C. The last K inhabits A by two generalizations, giving T:C. An ordinary S instance then gives S T:(U→V)→U→W→U. Generalize U,V,W. [composeAt, childAt and the two closed schemes](../../../../formal/Problem5/Work/Q005Ten.lean)

## Independent check of the general S T rule

**Ordinary theorem.** In the pure Curry Fω of the project, S T is typable iff T is typable. This uses existentially chosen well-formed contexts as in Problem 5. For the forward construction it already suffices that T have a closed proper type in its given context, even when the subject has free term variables. [Constructor grammar and typing rules](../../../../formal/Problem5/Omega.lean) · [Problem quantifiers](../../../problem.md)

**Arrow exposure.** For each finite kind κ, define a closed constructor jκ. At kind * take J=∀A:*.A→A. At κ=κ₁→κ₂ take λB:κ₁.jκ₂ with fresh B. Every expression has the indicated kind. Normalize a closed proper type σ by constructor β-reduction. Its normal form has a finite universal prefix followed by one of two heads. A proper type cannot have a constructor lambda at its root. An application in normal form has a neutral head, since constructor lambdas would reduce and both arrows and universals have kind *. Therefore after the prefix we have either an arrow or a variable applied to zero or more constructors. In the latter case closedness puts the head variable in the prefix; kinding forces it to be applied all the way to kind *. These claims use normalization of the simply kinded constructor calculus. [BLRU97, §§1–2 for syntax and metatheory](../../../../sources/originals/BLRU97.pdf)

Given any judgment m:σ, instantiate the prefix variables in order at jκ for their respective kinds. In the arrow case the outer arrow survives, with closed children. In the neutral case the head's constant constructor discards its arguments and β-reduces to J. Instantiate J at J to obtain J→J. Thus a finite sequence of constructor conversions and implicit instantiations, valid at any term context, retypes m at a closed arrow A→B. The syntax of m is preserved throughout.

**Use twice.** When T:σ, bind f:σ, g:⊥ and x:⊥ inside the literal S, where ⊥=∀X:*.X. Expose f at A→B and specialize x at A to get f x:B. Apply exposure to the closed proper type B to give f x an arrow C→D. Specialize g at ⊥→C, apply to x:⊥, and finish (f x)(g x):D. Abstract and supply the original T:σ. The checked theorem `sFromTwoArrows` verifies this last construction given the two retypings. The normalization and exposure lemma above is an ordinary proof. [sFromTwoArrows](../../../../formal/Problem5/Work/Q005Ten.lean)

**Context and language boundaries.** For arbitrary existential T typings, first substitute the closed jκ for the variables in the finite ambient kind context. Standard kind-correct substitution in the typing derivation preserves the pure subject and gives closed term-declaration types and a closed result. Under a fresh binder use the lifted substitution; constructor equality is stable under this substitution. This works for open subjects as well. Conversely, stripping terminal conversion and quantifier rules down to the application in any typing of S T supplies a typing of T in the local environment. The every-closed-type exposure statement would fail for an inert primitive ground type with no elimination rule. The project's constructors have no primitive ground-type case. The kind * is a sort. A rigid free type variable in a *fixed* kind context also cannot be exposed merely by conversion; closing the context uses the existential quantifier on typability.

This retires the concrete ten-leaf tree and removes an outer S from an existential Fω-typability test. A general application of two closed typable children still requires a compatible function domain. The inclusion asked in TLCA Problem 5 remains open.
