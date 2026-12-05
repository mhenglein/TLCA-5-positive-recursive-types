# One shared constructor instance at both endpoints

Coordinator, 5 December 2026. Base `5d34fdcc11a0bbbcf5b4191961ca76470d20d899`. [Issue #23](https://github.com/mhenglein/positive-recursive-types/issues/23).

## Input and conclusion

In kind context Δ take F,G:κ→* and A,B:*. Let S = ∀X:κ.F X→G X. The proposed exact test is Δ;∅ ⊢ I:S→(A→B) iff there is **one** Δ ⊢ T:κ with F T β-convertible to A and G T β-convertible to B. The equal-family case includes ordinary one-sided constructor matching. Different witnesses for the two equations do not suffice.

## Construction and falsification

Induct on the full variable typing, carrying the original scheme, one shared specialized arrow, or a fresh universal over such a judgment, up to conversion. Prove stability under kinded constructor substitutions. A fresh universal can be instantiated; any arrow cannot convert to a universal. At the final arrow use both parts of constructor injectivity. For the converse, instantiate the original type exactly once, convert its arrow and abstract the variable. Link the exact lambda/variable typing equivalence using preservation of the root step I x → x at the same target type. Check the adversarial instance where each equation has a solution in isolation and together they are inconsistent. A matching decision procedure or an undecidability transfer needs a further proof for the extended constructor signature.
