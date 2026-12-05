# Exactly which word languages have a common usable Fω type?

**Status.** Ordinary proof, Q005/Q014, 2026-12-04, at base `63a165756cb2e222d7251ff9629bfb9038d3614f`. The width-two application and both projection choices have [checked witnesses](../../../../formal/Problem5/Work/Q005Stream.lean).

## Exact input and conclusion

For a finite string s on {+,−}, write W(s)=λp l z.e(s), where e(ε)=z, e(+s)=p e(s), and e(−s)=l e(s). Prefixes are read from the outside in. A word is balanced if it has equal numbers of pluses and minuses; its prefixes may have either sign. Define height(t) as the number of pluses minus the number of minuses in t. Let C be the [literal two-call consumer](attempt.md).

For any set G of finite words, the following are equivalent.

1. There exist one well-formed Fω environment Δ;Γ, one proper type Θ and one Z such that Δ;Γ ⊢ C:Θ→Z, and Δ;Γ ⊢ W(s):Θ for every s in G.
2. There exists h ≥ 0 such that |height(t)| ≤ h for every prefix t of every s in G.

This concerns one *simultaneous* input scheme. The derivations of the separate word judgments may vary. There is no bound on constructor kinds in (1).

## Necessity

Invert the outer abstraction of C with w:Θ. Under a,x,h₀, fix the two local result types A₊ and A₋ assigned to w K L x and w L K x in the application premises. Here h₀ is the collector variable. Open intervening universal binders at fresh rigid variables when inverting subsequent abstractions. Application generation can introduce other fresh kind variables. This fixes the two local derivations independently; the two uses of w need not choose the same instance. For any W(s):Θ, weaken into each environment, substitute for w and use subject reduction.

In the first orientation, L(K u) reduces to u. Adjacent −+ therefore cancel. This cancellation terminates, and its irreducible strings consist of pluses followed by minuses. Deleting −+ preserves the maximum height over all prefixes: the intermediate prefix drops by one then returns to its old height. It also preserves final height. Thus the irreducible string has exactly maxₜ height(t) leading pluses, where t ranges over prefixes including the empty one. The resulting lambda term is that many lambdas followed by x applied to one a for each remaining minus. Reversing the roles of K and L similarly yields −minₜ height(t) leading lambdas. These are literal reductions with x and a fresh variables. No η-conversion or normalization bound on arguments is required.

At a fixed proper type A, a term with m leading lambdas has m at most the number of arrows on A's normalized right spine. Open each universal with a fresh rigid variable and invert each abstraction at its exposed arrow. Taking h as the larger of those counts for A₊, A₋ proves the bound independently of k, constructor orders or any chosen interface for the steps. The earlier finite-kind obstruction excludes some shapes for step *declarations*. Here inversion and term substitution impose the bound on *every typing of the actual consumer*. [Spine proof](../../Q012/round-three/spines.md) · [BLRU97, generation and subject reduction](../../../../sources/originals/BLRU97.pdf)

## Sufficiency

Choose a closed proper Q, for example ∀X:*.X→X. Put H(X)=Q→X and Bᵢ=Hⁱ(Q). For a generic binary constructor E:*→*→*, use the following two proper types and word scheme. All i,j have kind *.

    Plus(E)  = ∀i j. E(H i,j) → E(i,H j)
    Minus(E) = ∀i j. E(i,H j) → E(H i,j)
    Seed(E)  = ∀i j. E(i,j)
    Θₕ       = ∀E. Plus(E) → Minus(E) → Seed(E) → E(Bₕ,Bₕ).

For s in G of total height e, traverse the word from the inside out starting at level −e. When the processed suffix has signed height t, assign its intermediate term type E(Bₕ₋ᵣ,Bₕ₊ᵣ) where r=t−e. This level is the negative of the unprocessed prefix height, so both indices exist. At the start, instantiate the seed z:Seed(E) at Bₕ₊ₑ,Bₕ₋ₑ. For a plus step use i=Bₕ₋ᵣ₋₁ and j=Bₕ₊ᵣ. For a minus step use i=Bₕ₋ᵣ and j=Bₕ₊ᵣ₋₁. Each next level is still in range, so each predecessor exists. At the end r=0. Abstract p,l,z and generalize E. Each s thus has type Θₕ regardless of its final height.

For the first occurrence of w in C instantiate E at λi j.j. The two step types become ∀i j.j→H j and ∀i j.H j→j. They type K and L when a:Q. For the second occurrence use λi j.i. The types become ∀i j.H i→i and ∀i j.i→H i, typing L and K. Give the bound x type ⊥=∀X:*.X; each call can specialize it at its own projected Seed(E). Both results have type Bₕ. With collector Bₕ→Bₕ→Q we have the closed judgment

    ⊢ C : Θₕ → Q → ⊥ → (Bₕ→Bₕ→Q) → Q.

For a balanced language e=0 throughout the language. We can strengthen the construction by replacing Seed(E) with E(Bₕ,Bₕ) and giving x:Bₕ. This second scheme needs no bottom-typed input. The Lean identity control uses it with h=2. Arbitrarily many operations are allowed. For example, (+−)ᵏ and (−+)ᵏ for every k fit a single h=1. The balanced words +ᵏ−ᵏ over all k do not fit any input at any finite kinds.

## Testing a set of numerals

**A set of Church numerals fits one usable input of M iff it is finite.** More precisely, for each k there is one closed input N≤k with spectrum *exactly* {0,…,k}. The all-kinds necessity is in the [attempt](attempt.md). The converse below uses a finite allowance in a two-index iterator. Compared with the existing numeral-indexed scheme, the quantified seed lets different iteration counts finish at the same result type. [Earlier two-index iteration](../../Q012/round-three/iteration.md)

For binary E and unary F,J at proper-type indices put

    Step(E,F,J) = ∀i j. E(F i,j) → E(i,J j)
    N≤k = ∀E F J. Step(E,F,J) → Seed(E) → ∀i j.E(i,Jᵏ j).

For m≤k, type the literal Church numeral m̄ at N≤k by opening its result at arbitrary i,j. At the seed variable use E(Fᵐ i,Jᵏ⁻ᵐ j). Applying its shared step m times decreases the F exponent by one and increases the J exponent by one at each use. The endpoint is E(i,Jᵏ j). This supplies m̄:N≤k.

Conversely choose E(i,j)=j, F the identity constructor and J=H. K inhabits the step. Supply a fresh variable z:∀i j.j as the seed, choose the output index j to be a fresh rigid proper atom α, and fix any proper i. If m̄:N≤k, then m̄ K z:Hᵏα. This reduces to m leading lambdas followed by z. The right-spine bound gives m≤k. These arguments establish the exact spectrum without bounding the derivation.

**Use the same N≤k at M.** Take h=k+1 in the word construction. Under n:N≤k we show Wₙ:Θₕ. Fix generic E, p:Plus(E), l:Minus(E) and s:Seed(E).

1. l s has type ∀i j.E(H i,j), by choosing s at E(i,H j) under fresh i,j.
2. In n l use the family E′(u,v)=E(H v,u) and both transitions H. The required step takes E(H v,H u) to E(H² v,u); use l at H v,u. The required seed is ∀u v.E(H v,u), supplied by l s from step 1. Thus n l (l s) has type ∀u v.E(Hᵏ⁺¹ v,u).
3. In n p use E″(u,v)=E(Hᵏ⁺¹ u,v) and both transitions H. The required step takes E(Hᵏ⁺² u,v) to E(Hᵏ⁺¹ u,H v); use p at Hᵏ⁺¹ u,v. The result of step 2 supplies its seed by instantiating the fresh variables in reverse order and generalizing. This changes no term. Now n p (n l (l s)) has type ∀u v.E(Hᵏ⁺¹ u,Hᵏ v).
4. Specialize u=H Q and v=Q. The result is E(Bₖ₊₂,Bₖ); one p at Bₖ₊₁,Bₖ takes it to E(Bₖ₊₁,Bₖ₊₁). Abstract and generalize to get Wₙ:Θₕ. Applying the already typed C gives M:N≤k→Q→⊥→(Bₕ→Bₕ→Q)→Q.

This is a same-term derivation for every finite allowance k, including k=0. An arbitrary finite input collection is contained in one initial segment; the empty collection also uses k=0. Infinite collections fail the necessary bound. Thus there is no single maximal finite allowance, even though every individual target input admits only finitely many numerals.

**Boundary at I.** For every k, I itself cannot inhabit N≤k. Rigidly open E,F,J and invert I at its first arrow. With f:Step(E,F,J), the same bare f would need type Seed(E)→∀i j.E(i,Jᵏ j). Every arrow typing of f instead has a normalized domain headed by the rigid E: specializing its two indices yields E(F i,j), and fresh generalizations or constructor conversion preserve that head. Seed(E) starts with a universal, so it cannot be this domain. Thus even the union of these inputs, which covers every numeral, misses an actual argument of M. The separately checked identity input P supplies it.

## Stronger claims to avoid

The graph test applies to the specific *closed* M and C W(++--); C alone has a different graph. Finiteness of the numeral spectrum in every input of M does not exclude I from that input. The exact typing M I in the attempt refutes that use of the obstruction. The next obligation for an exclusion remains forcing an unbounded spectrum in one admissible interface, or finding an independent contradiction that reaches every identity type.
