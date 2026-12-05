# A shared observer forces a source cycle and still admits K in System F

Q050 · 2026-12-05 · obstruction chat · completed. Base `a1acff0a6d9e394b46c3bc0a5d61c376f2f4d86f`. [Initial proof outline](proof-outline.md) · [Lean module](../../../../formal/Problem5/Work/Q050SharedObserver.lean)

## Exact family and verdict

Let K=λa z.a. For every natural n, starting at zero, the closed subject is the literal application Hₙ K with

    Hₙ = λp x h j. j (h x) (h (p x)) (h (pⁿ x)).
    p⁰ x = x                    pⁿ⁺¹ x = p (pⁿ x).

The head of the three-argument application is the bound j. The iterated term uses `Q010.iterTerm`. At n=0 or n=1 the repeated observation remains a separate occurrence. There is no reduction or identification of the repeated subterms.

**Proved for every n.** Every positive semantic assignment to Hₙ K gives the actual K argument a recursive endomorphism. The closed application is positively typable, has no ordinary simply typed derivation in any environment, and has a closed Curry System F derivation. The same explicit target input type refutes the universal operator condition of #52 for every member.

## What every source assignment forces

Work in Q038's model of predicates on infinite input/output paths. Fix *any* list of semantic values Γ, any n, and any value assignment v to the literal sites of Hₙ K satisfying `RawLaws Γ (subject n) v`. Let X be the label of the x declaration in Hₙ. Let Z be the label of K's second, unused declaration. Then

    v(actual K argument) = arrow X X         X = arrow Z X.

Here X is the actual binder label inside Hₙ, independently of the enclosing assignment. Inverting Hₙ alone, at any semantic arrow P→T, gives P=X→X and T=X→T′ for some X,T′. Indeed, both occurrences of h use the same declaration. Injectivity of semantic arrows equates the inputs from h x and h (p x). Those inputs are x and the result of p x. The input of p is again the same x. Thus p has value X→X. The third observation is unrestricted for this inference. The outer application equates P with the value at its literal argument site. Inverting K gives P=A→(Z→A) for its actual binders A,Z. Comparing the arrows gives A=X and X=Z→X. The proof applies to every raw assignment, including the assignments supplied by `sourceEquations` and `rawAssignment` from actual source typings. See `headForces` and `forcedCycle`.

Ordinary simple types cannot support this loop. For a direct formal check, interpret each simple atom on a path by its first direction bit, and each arrow by the Q038 arrow. Taking the output projection of an arrow recovers its codomain. If that projection fixed the value of a finite simple type, following its finite chain of codomains would give an atom fixed by output projection. The all-input path distinguishes the atom from its projection. Inverting any ordinary typing of the actual K and applying `headForces` would force precisely such a fixed point at K's first parameter. `notSimplyTyped` covers every n, environment and proposed simple result type.

## Actual positive source typing

Set R=μX.(o→X), with o a free type atom. Under p:R→R, x:R, h:R→o and j:o→o→o→o, each iterate has type R and each observation has type o. Abstracting the four binders gives the operator type. Under a:R, abstract the discarded z:o to type λz.a at o→R, then fold it to R. This gives K:R→R. Literal application proves

    [] ⊢ Hₙ K : R → (R→o) → (o→o→o→o) → o.

## Actual System F escape

Write B=∀X:*.X, Y=∀X:*.X→B→X, U=∀X:*.X→B, and J=B→B→B→B. Let T₀=B and Tₖ₊₁=B→Tₖ. Use the single context p:Y, x:B, h:U, j:J. If pᵏ x:Tₖ, instantiate p at Tₖ and apply it to that iterate to get pᵏ⁺¹ x:Tₖ₊₁. Now specialize the same h at T₀, T₁ and Tₙ and apply j. All types and instantiations are proper. The resulting judgments for every n are

    [] ⊢ Hₙ : Y → B → U → J → B
    [] ⊢ K  : Y
    [] ⊢ Hₙ K : B → U → J → B.

K's proof abstracts a:X and z:B and generalizes X. Both x:B and h:U are bound by the head. The closed proof requires no closed inhabitant of B. `systemFTarget` is a judgment in the restricted `Q043ConsumerSets.SystemF` syntax; `omegaTarget` embeds it into Fω.

The growing sequence of displayed types describes one derivation. To rule out *every* possible cycle at the particular input Y, use #52's `rejectsK`: a cycle at Y would reject K, which has the checked typing at Y above. The [cross-commit check](criterion-check.lean) proves both ¬CycleDomain [] Y and, for every n, ¬ForcesCycle Hₙ using the coordinator's [pinned criterion](https://github.com/mhenglein/positive-recursive-types/blob/c39ab8ec0e2abc5717321331593e1f1525ddfab3/formal/Problem5/Work/Q050CycleConsumer.lean). This rejects this family. Whether a different positive operator can enforce a target cycle remains open.

## Verification and next test

In `formal/`, run `lake build +Problem5.Work.Q050SharedObserver` and `lake env leanchecker Problem5.Work.Q050SharedObserver`. To replay the criterion corollaries, combine the new module with the coordinator's `c39ab8ec0e2abc5717321331593e1f1525ddfab3` in a private checkout. Build both Q050 modules, then run `lake env lean` on `criterion-check.lean`. The main proof module builds from the stated base alone. Independent raw terms at n=0,1,3 agreed by Lean definitional equality, and Q004 reported a positive recursive graph with 13 vertices for each. Those finite tests supplement the unbounded proofs.

The missing bridge for a future candidate is a target constraint that ties together h's input types across separate observations. Additional iterate depths in this literal family preserve the same closed input Y.
