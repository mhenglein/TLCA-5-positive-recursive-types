# One output cycle and an unbounded numeral demand

**Date and scope.** 2026-12-04, Q005 obstruction work, fourth pass. Base `63a165756cb2e222d7251ff9629bfb9038d3614f`. Related to Q014 (#16) and the fixed-right-identity reduction (#18).

## Exact question

Can one shared higher-order input force both increasing and decreasing stream depths, in one closed term whose positive type graph has only the marked output loop R=q→R?

**Result.** The candidate below satisfies the exact graph criterion. In *every* Fω arrow typing of the candidate, its input type admits only finitely many Church numerals. This holds at arbitrary finite kinds. The same candidate has a System F typing at an inhabited input and an Fω typing at the polymorphic identity input. Thus the candidate is ruled out as a separator. The [word-spectrum theorem](word-spectrum.md) also characterizes when one word input can serve an entire language, including languages with different final heights. A collection of numerals fits a single input of M exactly when the collection is finite.

## Assumptions and definitions

Use literal Curry terms, K=λr y.r, L=λr.r a with a bound in C, and Church numeral k̄=λs z.sᵏ z. Application associates to the left. Define

    C   = λw a x h.h (w K L x) (w L K x)
    Wₙ  = λp l s.p (n p (n l (l s)))
    M   = λn.C Wₙ.

The subscript n denotes a bound *term variable*. It need not be a numeral. All three displayed applications involving n or C remain in the subject. On substituting k̄, Wₖ̄ reduces to the Church word with k+1 plus signs followed by k+1 minus signs, read outside to inside. The single extra p and l are significant. Without them, the closed expression has two cyclic vertices and the graph filter finds an unfold-only cut.

## Method

First fix the syntax and check the merged graph. Next extract a restriction that applies to **each** target arrow typing before choosing a representation for R. Finally test both the strongest exclusion and its boundary by constructing target derivations. The [replay](replay.py) uses the base's literal Q004 equations and source certificate verifier. It independently counts leading lambdas by normal-order head reduction on the original de Bruijn terms.

    PYTHONDONTWRITEBYTECODE=1 python3.11 research/work/Q005/round-four/replay.py

M gives 16 quotient classes, root 15. The only cyclic class is 11 with children (4,11). Its domain 4 cannot reach 11. Class 11 occurs both at a lambda and in function position. The concrete C applied to the closed word ++-- gives 14 classes with the same single marked loop (3,11) at 11. Certificate replay passed on both. The finite operational comparison covered all 511 words of length 0 through 8 in both orientations and the nine padded numeral inputs 0 through 8. The proofs below have no search bound.

## Result and evidence

**Positive judgment.** Let R=μt.q→t, E=R→R, and N=E→E. With x:R and a:q, both K and L take E, by one fold on λy.r and one unfold on r, respectively. Under n:N, Wₙ:E→E→R→R. Taking h:R→R→q gives

    ∅ ⊢ M : N → q → R → (R→R→q) → q.

Here q is a free type atom. Lean checks the literal derivation. [candidateSource](../../../../formal/Problem5/Work/Q005Stream.lean)

**Why the source seed is bound.** More generally, for any simple D, no closed source term has type μt.D→t (t absent from D). Interpret every free atom as true in the two-element Boolean algebra, the arrow by material implication, and each valid positive μ by its least fixed point. Signed monotonicity follows by induction: implication reverses the first argument and preserves the second, and pointwise ordered monotone endomaps have ordered least fixed points. Capture-free substitution commutes with evaluation, so root fold and unfold preserve truth. Induction on typing shows that true assumptions entail a true result: for lambda introduction check the body when its parameter is true, and application uses modus ponens. Every simple D evaluates to true by induction, hence t↦(D⇒t) is the identity and its least fixed point is false. This rules out closing the seed at R even if the proof uses other valid positive recursive types internally. Closed operations at R→R remain available. This source observation applies to the whole one-output-cycle fragment with simple D.

**All-kinds input restriction.** In any legal Δ;Γ let M:Θ→Z. Then there is a natural b such that, for every k with Δ;Γ ⊢ k̄:Θ, one has k+1 ≤ b. Invert the outer lambda. Under n:Θ reduce the C redex once, keeping n as a variable. Invert the three remaining lambdas and the applications headed by h to expose a fixed typing of the first observed result Wₙ K L x at some type B. If the resulting lambda types have outer quantifiers, first open them at fresh rigid variables of the corresponding kinds. Application generation may also extend the kind environment. All these choices are made once, before k is chosen. Weaken any typing of k̄:Θ to this local environment and substitute for n. Subject reduction types the result at the very same B. It reduces to k+1 leading lambdas followed by the neutral x applied to k+1 copies of a. The number of leading lambdas cannot exceed the right-spine arrow count of the β-normal B, with universal binders opened rigidly. Take b to be that count. The result still holds if B contains arbitrarily high-kinded bound or free constructors. [Spine bound](../../Q012/round-three/spines.md) · [BLRU97, generation and Theorem 2.18](../../../../sources/originals/BLRU97.pdf)

This excludes *every* input containing all numerals, in particular the ordinary Church numeral type. It also excludes an input containing zero and closed under an endomorphism that sends k̄ to a reduct (k+1)̄ for every k. Iteration and subject reduction would put all numerals at that same type. Neither exclusion assumes a particular Fω translation of the recursive source type.

**System F control.** Write P=∀A:*.A→A, X=P→P, and Z₀=∀F B:*.F→B→B. Zero inhabits Z₀. Given n:Z₀, Wₙ has the composition type ∀A B D:*. (B→D)→(A→B)→A→D. Each n call preserves its second argument's type even though its first arguments p and l differ. For a:P and x:X, instantiate the first use of w at X,P,X and the second at X,P→X,X. Both return X. Thus M:Z₀→P→X→(X→X→P)→P in the empty contexts. Lean checks M, zero, and their literal application. [candidateTarget and appliedToZero](../../../../formal/Problem5/Work/Q005Stream.lean)

**Identity control for #18.** M also accepts I at exactly P. When n:P, specialize n once at the entire type of p and independently at that of l. This types n p at p's type and n l at l's type, so Wₙ uses two steps in each direction. Take the width-two scheme in the [word proof](word-spectrum.md). For V=P→P→P, the closed judgment is

    ∅;∅ ⊢ M : P → P → V → (V→V→P) → P.

The two P inputs here are n and a. The proof uses a binary constructor parameter, proper-type quantifiers for the two coordinates, and constructor β-conversion for its two projections. Lean checks both this arrow and the literal M I. The finite-numeral bound and the identity condition are therefore genuinely different tests. [candidateAtIdentity and appliedToIdentity](../../../../formal/Problem5/Work/Q005Stream.lean)

## Limits and next question

The quantifier order is “for every target typing there exists a finite bound.” No single bound works for all choices of input; the [finite-allowance typings](word-spectrum.md#testing-a-set-of-numerals) accept the full initial segment 0 through k at one input for each k. The ordinary negative result concerns a spectrum of arguments. It gives no non-typability verdict for M, M I, or the #16 fragment. Whether that fragment has a separator remains **UNKNOWN**.

Can a finite one-cycle client force a usable input that contains zero *and is closed under Church successor* in every target typing? For the fixed-right-identity route, one must instead exclude every admissible type of the identity at the last application. The two explicit controls exhibit the missing premises for M.
