# One shared declaration for the identity

Issue #64, 2026-12-05. Base `2b9d4868a7c3285ea37010c168772709859da382`. Test whether one Y can serve both ∀A.A→A and (∀A.A)→(∀A.A→A) when I:Y. Track one of three properties of the arrow under each universal telescope: convertible endpoints, universally headed input, or universally headed output. Show that constructor substitution, conversion and fresh universal introduction preserve the property. Open the generic endomorphism at a rigid variable to eliminate the last two alternatives. Test the two positive identity typings separately. Goal: a choice-independent incompatibility of declarations, with no restriction on constructor kinds.

## Exact result

For each finite Fω kind context Δ, each Γ, and each typing Δ;Γ ⊢ I:Y, there is one choice from the following three alternatives. It works simultaneously for **every** variable arrow Δ;y:Y ⊢ y:A→B.

1. A and B are constructor-β-convertible.
2. A is constructor-β-convertible to a universal type.
3. B is constructor-β-convertible to a universal type.

The alternatives may overlap. The order of quantification matters. Let P=∀A:*.A→A and ⊥=∀A:*.A. If y:Y can also supply P, instantiate its body at a fresh rigid parameter. The universal-input and universal-output alternatives are impossible at α→α. Thus every arrow instance is diagonal, even if its own derivation uses unrelated, higher-kinded instantiations.

More precisely, for any set S of proper type pairs in Δ (finite or infinite), there is **one** I-inhabited Y whose variable supplies P and every A→B in S iff A≡βB for every (A,B) in S. In the reverse direction take Y=P. In particular I:P and I:⊥→P hold individually, yet no common declaration can supply both. See `trichotomy`, `commonArrowsIff`, `separateTypings` and `noShared` in the [Lean proof](../../../../formal/Problem5/Work/Q017CommonArrows.lean).

## Proof

In a literal arrow typing of I, the ordered generation theorem for its body x yields either a chain of constructor eliminations or a final universal introduction (up to conversion). In the latter case the output is universally headed. In the former, an input that cannot convert to a universal cannot be instantiated. The entire chain then preserves conversion with the input. This leaves precisely the three sufficient alternatives above. [Ordered instances](../../../../formal/Problem5/Work/Q024OrderedInstances.lean) · [Rigid eliminations](../../../../formal/Problem5/Work/Q026Telescope.lean)

The kernel proof carries the chosen alternative through all steps of the typing derivation. An arrow carries the endpoint evidence; any number of universal binders may surround it. Conversion preserves the wrapper. Constructor substitution preserves convertible endpoints and universal heads. Generalization adds a wrapper; instantiation removes it by injectivity of universals and applies a substitution. A derivation for the variable declared at Y preserves that same choice, including under fresh kind binders. This proves the claim directly without guessing telescope length, normalizing arbitrary inputs, or enumerating instantiations.

## A literal nonlinear beta step

Take C=P→(⊥→P)→P. The following are closed pure terms.

    M = λh.(λd.h d d) I
    N = λh.h I I

M →β N in one step. For every Δ, Δ;∅ ⊢ N:C→P. For every Δ and every T, **Δ;∅ ⊬ M:C→T**. At a different input Δ;∅ ⊢ M:(P→P→P)→P. Thus the original term remains Fω-typable. All four statements are kernel-checked in `Collector`.

For the negative direction, keep the application to I intact and inspect its operator premise. It gives a declaration for d inhabited by I. The fixed declaration of h has arrow head, so its first arrow fixes the required input P up to conversion, and leaves precisely (⊥→P)→P up to subsequent variable generalizations, instantiations and conversions. The first occurrence of d therefore forces the diagonal alternative. The second requires ⊥→P, whose endpoints have distinct normal forms. The proof tracks this contradiction under every kind generalization in the application derivation. Checking only the two arrows appearing in one selected derivation would not prove the quantified failure. The positive reduct uses its two literal copies of I at different types.

## Limits and next obligation

This gives an exact-type failure of nonlinear β-expansion with a closed identity operand. In contrast, the [one-use expansion theorem](../../../../formal/Problem5/Work/Q039LinearExpansion.lean) preserves the exact result. The proof constrains the prescribed collector type C. The term M has the homogeneous control typing above. For #18 and #54, the outstanding obligation is an actual positive context forcing these two demands at a shared site across every target typing. The common declaration for B in [#54](https://github.com/mhenglein/positive-recursive-types/issues/54#issuecomment-7441057198) shows how constructor projections can otherwise avoid a conflict. TLCA Problem 5 remains open.

## Replay

From `formal/`, run `lake build +Problem5.Work.Q017CommonArrows` and `lake env leanchecker Problem5.Work.Q017CommonArrows`. The development uses ordinary Curry Fω and constructor β-conversion at arbitrary finite kinds. The handwritten proof and all controls use the same literal de Bruijn terms as the checked judgments. Independent review remains pending.
