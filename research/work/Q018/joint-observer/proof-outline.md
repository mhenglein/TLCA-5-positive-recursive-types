# Splitting a shared count at a fixed type

Q018, 2026-12-05. Base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`. Ordinary proof.

## Exact input and conclusion

Let K=λr y.r, L=λr.r a, I=λr.r and D=λf k r.k (f (f r)). Application associates to the left. Define the closed literal subject

    J = λn a x.(λd.n (d K) (n (d L) I) x) D.

Write S(p,l) for the closed λp l a x with the identical body using p in the outer count position and l in the inner one. Write m̄=λf z.fᵐ z. If ⊢J:Θ→T, any two numerals inhabiting Θ can independently fill the two positions while preserving T. All bounds below apply at every finite constructor kind.

* At any fixed such arrow the numerical spectrum of Θ is finite, although J m̄ reduces to λa x.x for **every** m.
* Put P=∀X:*.X→X and take the fixed output T₀=∀A:*.P→A→A. A set of numerals is contained in one input of J at output T₀ iff the set has at most one element. Every singleton occurs, with unbounded choice of its sole element.

## Necessity

In a typing derivation for a term with one declared variable n:Θ, color each free occurrence of n independently. Give both colors the original declaration. Each variable rule still has its old type, and all other rules replay. In a constructor generalization both copies receive the same lifted declaration. This is the inverse-renaming lemma for a possibly noninjective map of term indices. Open the outer arrow at a fresh n:Θ before recoloring. Abstract the two variables afterwards. Thus J:Θ→T implies S:Θ→Θ→T for these exact Curry subjects.

Let p̄,l̄:Θ. Applying S yields the same fixed T. With a,x neutral the body reduces to L^(2l)(K^(2p) x). Indeed each application of D f precomposes its continuation with two f steps. The inner continuation is I. Cancel each L(K r) by two β steps. If p≥l the closed result has 2+2(p−l) leading lambdas. If p<l its body after λa x is x applied to 2(l−p) copies of a. On the true diagonal there is no trace of either count in the normal form.

Normalize the closed proper T once. Let b be its right-arrow spine, skipping universals. Subject reduction and the leading-lambda bound give 2+2|p−l|≤b, choosing the larger count in the outer position. Thus any nonempty spectrum lies in a finite interval measured from its least element. At T₀ the spine is exactly two. The spectrum has at most one element. This argument needs neither parametricity nor a kind cutoff. [Normalization and spine bound](../../../../formal/Problem5/Work/Q023Normalization.lean) · [Subject reduction](../../../../formal/Problem5/Work/Q015Reduction.lean)

## Constructing each singleton

For proper-type indices i,j and E:*→*→*, F,H:*→*, define

    Bₘ(E,F,H) = ∀i j. E(Fᵐ i,j) → E(i,Hᵐ j)
    Θₘ = ∀E F H. B₁(E,F,H) → Bₘ(E,F,H).

The literal m̄ inhabits Θₘ by using the shared step m times. This is exactly `Q012Clients.twoIndexNumeral .star .star m`. Let H(X)=P→X and let H² denote its twofold composite. The one declaration for d is

    ∀E F H. B₁(E,F,H) → ∀i j Y. (E(i,H² j)→Y) → E(F² i,j) → Y.

Here H² inside this display means the square of its *bound* constructor. D has this type. With indices F i,j the inner f sends E(F² i,j) to E(F i,H j). At i,H j the outer f sends this to E(i,H² j). The continuation consumes it.

For d K choose E(i,j)=j and use P→(−) for both constructors. K has B₁ at this projection. For d L choose E(i,j)=i, with a:P. L has B₁ there. Generalizing and specializing the unused indices gives the two actual step types

    d K : ∀i Y. (H² i→Y) → i→Y
    d L : ∀i Y. (i→Y) → H² i→Y.

Fix a fresh A:*. For the inner n at Θₘ choose E(i,j)=j→A and use H² for both constructors. The inner step d L has the required B₁. Instantiate the result at i=j=A. Starting from I:A→A gives a continuation H^(2m) A→A. For outer n choose E(i,j)=i→A with the same H². The required step is d K. Starting with that inner continuation now gives A→A, so its application to x:A has type A. The generalization over A takes place under n:Θₘ, which is closed. Hence ⊢J:Θₘ→T₀ for every m, and the preceding upper bound proves each spectrum is exactly {m}. The empty set can use Θ₀. [Two-index numeral](../../../../formal/Problem5/Work/Q012Clients.lean)

## Discriminating tests and limit

The term with a single use f r in D only has a two-vertex cycle that fails the mixed-cycle test. Sharing f across both steps enforces one marked output loop in the tested subject. The [replay](replay.py) checks the exact graphs, the 9 diagonal normal forms and every mixed pair in {0,…,8}². The proof covers unrestricted counts. No target typing of this client at T₀ can force unboundedly many counts at one domain. Whether another positive client forces a usable unbounded successor orbit is open.
