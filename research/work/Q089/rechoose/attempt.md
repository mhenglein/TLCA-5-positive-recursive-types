# Retyping and the shared Church numeral

Coordinator, base `316cdd531e30f083287cc2a8ee81eaa329e702df`. [Initial proof route](proof-outline.md) · [Issue #91](https://github.com/mhenglein/positive-recursive-types/issues/91)

## Exact result

Write K = λx y.x and Pₐ = λr.r a. Set Mₙ = λa.(λs.(λz.s K) (s Pₐ)) (Church n). Every Mₙ is positively typable. At n ≥ 2 every positive certificate has a guarded cycle among the types it both folds and unfolds. For n = 0,1 there are actual certificates using one unfold and no folds. All Mₙ have same-term Fω typings. The count is a natural number and the negative result quantifies over all possible source derivations. [Source necessity](../../../../formal/Problem5/Work/Q089Rechoose.lean) · [Target construction](../../../../formal/Problem5/Work/Q089Numeral.lean)

## Why the source proof cannot be changed

Given any certificate passing C107, forget the computed target indices. A raw variable, abstraction or application now has a finite arrow shape. A shape A can flow to B when A is the empty leaf, B is the store leaf, or A = B. The relation is transitive. The syntax-directed judgment `Weak` allows such a conversion after any rule. The proof `weakOfSafe` handles all source casts and shares each binder's shape across its occurrences.

Both calls to the bound numeral require an arrow since their operator is a variable used as a function. The actual numeral is a lambda and cannot supply the empty leaf. Both K and Pₐ therefore have the same input shape to their two uses of that variable. Similarly this shape must itself be an arrow U→V, because the numeral's step is a function and each supplied step is a lambda. In s (s rest), the inner application gives V and the outer one expects U. Hence V flows to U. Returning a lambda in K excludes V = empty. Applying its argument in Pₐ excludes U = store. Thus U = V. This argument uses only the first two calls, regardless of the rest.

Peel now forces U to be an arrow A→B. In K : U→U, the inner lambda returns x:U at B, giving U→B in the flow relation. In Pₐ : U→U, r a returns B at U, giving B→U. These simultaneous flows reduce to B = U since U is an arrow. Finite size rules out U = A→U. The result excludes *every* passing positive certificate, not just one particular recursive assignment. The weak judgment is used only as a necessary consequence of passing.

For source existence at every n choose R = μX.q→X. K uses one fold and Pₐ uses one unfold at R. For n = 0 or 1 instead choose R₂ = μX.q→q→X. Both operations have type R₂→(q→R₂), using only an unfold in Pₐ. The step can produce a type different from its argument until the numeral actually calls it twice. In the earlier C007 open test, retype the carrier at q→R and unfold the output of r a. This passes at every count. [Cutoff and separate control](../../../../formal/Problem5/Work/Q089Rechoose.lean)

## How the target succeeds

Fix a closed proper type D for a. Write h(X) = D→X. Quantify C of kind *→*→* and give the shared step the method ∀X Y. C X (h Y) → C (h X) Y. A literal n-fold iterator accepts this method and returns a method of type ∀X Y. C X (hⁿ Y) → C (hⁿ X) Y. The induction applies the same variable at new indices at each call. The first projection C X Y = X allows K at the step. The second projection C X Y = Y allows Pₐ. They instantiate the same declaration of the bound numeral. No projection is added to the raw term. `boundedAtType` also proves a limitation of any construction. Mₙ β-reduces to λa z.λu₁…uₙ.z. The all-kinds uniform leading-lambda bound for a fixed proper type bounds n+2, independently of the well-formed term context. [Kernel proof](../../../../formal/Problem5/Work/Q089Numeral.lean) · [Leading-lambda theorem](../../../claims/C025.md)

## Checks and remaining question

Run `python3 -EB research/work/Q089/rechoose/controls.py`. Across 1,444 pairs of finite shapes through height two, 133 admit both operations, and none of these also meets the repeated-step flow. The checker separately reconstructs and verifies positive type equations for the literal terms at counts 0–16. A capture-avoiding normalizer checks the complete de Bruijn normal form at each count. These finite controls complement the unbounded Lean results. From `formal/`, run `lake build Problem5.Work.Q089Numeral` and `lake env leanchecker Problem5.Work.Q089Numeral`. [Control program](controls.py)

To extend the translation, identify a checkable condition for combining several opposed uses of one shared value through a higher-kinded constructor. It must support the same literal variable at every occurrence. Collections of individually valid typings alone do not supply that declaration.
