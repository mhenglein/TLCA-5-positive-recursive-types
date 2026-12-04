# Why a fixed image of the recursive type cannot translate this fold

**Result.** Let Q and S be any proper Fω types in a well-formed kind context Δ. In the term context g : Q → S, the judgment g : S is impossible. Q and S may contain constructors of arbitrarily high kind. They may share free constructor variables in Δ.

In the positive calculus put R = μp.q → p. One fold derives g : R from g : q → R. Consequently any translation that maps each source type to a fixed target type, maps arrows to arrows and contexts pointwise, and preserves the assigned result type fails on this derivation. This conclusion also applies if the preservation equations hold only up to constructor β-conversion. Choosing Q or S after inspecting this single derivation still cannot give this particular judgment.

## Proof

Use the Curry presentation with constructor β-conversion, fresh constructor generalization and kind-correct instantiation. Write nf for the unique β-normal form up to renaming bound variables. Well-kinded constructors have such normal forms. The Fω rules, embeddings of constructors and normalization results used here are in [BLRU97, §§2.3-2.4, lemma 2.8(i), proposition 2.10 and theorem 2.21 with corollary 2.22](../../../sources/originals/BLRU97.pdf).

Suppose the declared type of g is D and nf(D) has an arrow at its root. The normal form of every type assigned to the *bare variable* g in this context is a finite string of vacuous universal quantifiers around nf(D). A quantifier is vacuous when its bound variable does not occur in its body. To see the invariant, induct on the typing derivation, allowing extra fresh kind variables.

- Lookup gives D with an empty string. Arrow introduction and elimination have different term subjects.
- Generalization adds a variable fresh for the term context. It is therefore absent from D and its normal form. By induction the other binders are vacuous. The new binder is vacuous too.
- Instantiation requires a universal at the head. Because nf(D) has an arrow at its root, the binder removed belongs to the vacuous string. Choose binder names fresh for the instantiating constructor. Reducing the quantified body before substitution and substituting into that reduction shows the same normal form with its head binder removed.
- Conversion preserves the unique normal form. Structural weakening, when explicit, preserves the declaration of g and the same invariant.

Take D = Q → S. Its normal form contains nf(S) strictly below its root. Each vacuous prefix only increases its size. The equality of finite normal forms required for the result type S is impossible.

The same proof applies to g : H[S] whenever nf(H[S]) has an arrow at its root and contains nf(S) as a strict subtree. For example, any nonempty context built from arrows with the hole below an arrow satisfies both tests. The pure term g itself has many Fω typings, including the declared one. What fails is the demand for a specific context and result at the same time.

## A finite approximation and its limit

Here is one alternative that the theorem leaves open. Restrict the source language to atoms, arrows and R. Fix target images of the atoms, with q translated to Q. Define E₀ = ∀X:*.Q → X with X fresh for Q, and Eₙ₊₁ = Q → Eₙ. A fold from Q → Eₙ can return Eₙ₊₁ by definitional equality. An unfold at Eₙ₊₁ returns Q → Eₙ. At E₀ instantiate X with E₀ to get Q → E₀. None of these steps changes the term.

These rules give a sufficient certificate if one can annotate the occurrences of R throughout a finite derivation with natural numbers. Use the same annotated types at each shared assumption and each arrow-rule interface. Check a fold and an unfold against the three local cases above. Induction then gives a literal System F typing of the subject, provided the atom images are System F types. This precise strategy cannot cover every input even for this R: (2 2) K has a positive derivation using only R and has no System F typing. Its published Fω typing illustrates the value of allowing constructors of higher kind. [TLCA5, p. 1](../../../sources/originals/TLCA5.pdf) · [Q010](../../questions/Q010.md)

## What remains for #3 and #14

The original problem lets the target choose both context and result. To obtain a separator this way, one would have to show that typing its syntax forces the incompatible judgments in *every* Fω assignment. A positive inclusion result could assign types that depend on a value, its uses or its typing derivation. The fixed-image proof does not decide either question. For the one-fold class, look for a common target assumption that supports both an abstract recursive operand and its unfolded arrow at a later use. Compare any proposed obstruction against the higher-kinded (2 2) K control. [Question #3](../../questions/Q002.md) · [Question #14](../../questions/Q012.md)
