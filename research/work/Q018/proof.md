# One fixed package, different word types inside it

**Status.** Ordinary all-kinds spectrum and decoder proofs, with concrete source and Fω certificates. Notation and literal subjects are in the [attempt](attempt.md).

## Construction contract

Fix a closed proper Q and an inhabited closed proper O. The checked construction uses Q=O=∀X:*.X→X. Write H(X)=Q→X, κ=(*→*)→*→*, Z=λF X.X and σt=λF X.F(t F X). These are constructors; σ is the index change associated with the pure word update G. For E:*→*→* put

    Plus(E)  = ∀i j. E(H i,j) → E(i,H j)
    Minus(E) = ∀i j. E(i,H j) → E(H i,j)
    W[t]     = ∀E. Plus(E) → Minus(E) → ∀i j. E(i,t H j) → E(i,t H j).

Each i,j has kind *. Let tₖ=σᵏZ, so tₖ H j is convertible to Hᵏj. The construction also needs to type operations with a *rigid*, arbitrary t:κ, including ones that do not encode a numeral.

**Empty and update.** ε:W[t] for every t because it returns the seed. G:∀t.W[t]→W[σt]. Under w:W[t], open the output at E,i,j. Its seed z has type E(i,H(t H j)). One l step gives E(H i,t H j). Instantiate w at E, pass the same p,l, and instantiate the two remaining universals at H i,j. Its result has that same type. One p step returns E(i,H(t H j)). This proves the literal G judgment. No commutation property of the unknown t with H is used.

**Shared observer.** With a:Q, x:⊥=∀X.X and h:∀X.X→X→O, the single value Cₐₓₕ has ∀t.W[t]→O. For w:W[t] choose E(i,j)=j in the first call. The steps specialize to K,L. In the other call choose E(i,j)=i and supply L,K. Set i=t H Q and j=Q in both calls. Then both results have type V=t H Q, and x can be specialized to V. Instantiate h at V. All five displayed term arguments are the original ones. The bottom type is used for a lambda-bound x and requires no closed bottom inhabitant.

## Exact word field and forbidden projection

For each k and every Church word W(s), one has W(s):W[tₖ] **iff** the word is balanced and every prefix has signed height between 0 and k. Here s lists the two operations from outside to inside, and height is the number of pluses minus minuses.

For necessity choose the first-coordinate projection and instantiate i at a fresh rigid proper atom α. Applied to neutral x:α, the reversed K/L realization has result α. It reduces to a string of lambdas followed by x applied to zero or more copies of a. A lambda cannot inhabit α, and a variable declared at rigid α cannot take a term argument. Hence both counts are zero. Cancellation of adjacent −+ in the reversed word therefore forces the original word to be balanced with nonnegative prefix heights. For the other projection choose j=α. The forward realization now has the fixed result Hᵏα. Its number of leading lambdas equals the maximum original prefix height, hence it is at most k. Both arguments allow arbitrary constructor kinds and fresh weakening. [Reduction and spine lemma](../Q005/round-four/word-spectrum.md)

Conversely traverse a balanced s from the innermost operation. At suffix height −d use state E(Hᵈi,Hᵏ⁻ᵈj). Its distance d is a prefix height of the unconsumed word, so 0≤d≤k. The Plus and Minus steps take the current state to its neighbor by proper-type instantiation. Both endpoints are E(i,Hᵏj). This derives W(s):W[tₖ]. In particular W(+ᵐ−ᵐ) occurs in this field precisely when m≤k.

## The aggregate program

Take the *one fixed proper type*

    B = (∀t:κ. W[t] → O → O) → O.

A package storing w:W[t] and r:O is λk.k w r at B: instantiate k at t. In U:B→B, the incoming package b:B receives one continuation generalized over fresh t. Under w:W[t], use the same g:∀t.W[t]→W[σt] at t, obtaining u:W[σt]. Use the same c:∀t.W[t]→O at σt, combine its result with the old r by j, and call k at σt with u and the combined result. The seed uses t=Z. Last inhabits ∀t.W[t]→O→O by ignoring the first argument. Thus P has the closed target type

    Q → ⊥ → (∀X.X→X→O) → Nat(B) → (O→O→O) → O,
    Nat(B) = (B→B)→B→B.

Every literal Church numeral has this same Nat(B). One zero state and a closed-over update really do support indefinitely many iterations at B. Constructor abstraction in the *continuation* prevents inferring a single field type for the extracted words. The proof checks the exact redex that binds g,c and the exact shared u rather than copying its uses in the target subject.

**No decoder at a common usable word domain.** Suppose Θ admits C:Θ→Z′ in some well-formed environment (C is the full two-call consumer). No Fω term at B→Θ can extract the first field of every canonical package. For every m, the closed word +ᵐ−ᵐ has type W[tₘ], so λk.k W(+ᵐ−ᵐ) o:B for any closed o:O. Weaken those closed typings to the given environment. Applying the putative decoder and reducing would type *all* those words at Θ, contradicting Q005's unbounded-prefix exclusion. In particular the ordinary untyped first projection lacks this decoder judgment for every such Θ, regardless of constructor kinds. Its pure β behavior on the packages is correct. The same contradiction applies to any implementation with that β behavior. [All-kinds language criterion](../Q005/round-four/word-spectrum.md)

## Exporting the field before observing it

**Every usable count input of P′ admits only finitely many numerals.** In a legal context assume P′:Ψ→T. Invert at the count binder and reduce the outer consumer applications with n:Ψ still a variable. Expose the first argument of the final h by typing generation, fixing some proper type A and any fresh kind variables needed there *once*. The final observer is *outside* the non-reduced n iteration, so that local application is already accessible. For any m̄:Ψ, weaken and substitute it. The exported word reduces to +ᵐ⁺²−ᵐ⁺²; that first observation reduces to m+2 leading lambdas followed by x applied to m+2 copies of a. By subject reduction and abstraction inversion m+2 cannot exceed the right-spine arrow count of the fixed β-normal A. No assumption on n's scheme or on its chosen instances enters this bound.

**Any prescribed finite count collection can still share an input.** For a chosen k put A=W[tₖ₊₂], the fixed answer for this run. Use the following types.

    Box[t] = (W[t]→O→A)→A
    U*     = ∀t.Box[t]→Box[σt]
    Ψₖ     = U* → (∀t.Box[σ² t]) → Box[tₖ₊₂].

The same literal update inhabits U* by applying g,c as before; this time the continuation is at its known next stage and has fixed answer A. The seed can be given Box[t] at any t, since ε:W[t]. Generalizing the two warmups at a fresh t gives their result type ∀t.Box[σ² t]. Within a numeral m≤k choose t=tₖ₋ₘ for that input and apply its first variable m times at the successive stages up to tₖ₊₂. Thus m̄:Ψₖ. At the final package the first projection receives w:W[tₖ₊₂] and returns w at exactly A. The single observer c can now use that stage. These steps type the literal P′:Ψₖ→Q→⊥→(∀X.X→X→O)→(O→O→O)→O.

In fact the numeral spectrum of Ψₖ is *exactly* {0,…,k}. Keep the same typed construction up to its exported word, before its final observation. Substituting a numeral m̄:Ψₖ would type the actual output word +ᵐ⁺²−ᵐ⁺² at W[tₖ₊₂]. The exact field characterization gives m≤k. Thus every finite collection fits and no infinite collection does. This does not make the existential package B usable as a raw word type.

## Verification boundary

The [Lean module](../../../formal/Problem5/Work/Q018Successor.lean) verifies the uniform pump and observer, the stable seed and endomorphism, the aggregate program's source and target typings, and the common numeral type for all n. It checks the export program at a universally quantified final stage. Specializing gives allowances zero and two. Three distinct numerals share the allowance-two input. Separate erasure equalities identify both programs with their literal pure syntax. Its finite typed certificates erase constructor abstractions and instantiations. Every accepted certificate produces the repository's Omega.HasType derivation. The bounded constructor normalizer supplies proofs of constructor conversion and makes no completeness claim.

The universal spectrum and decoder exclusions, and the export construction at arbitrary k, are ordinary proofs. The [independent graph and reduction replay](graph.py) checks both pure subjects. A finite client that both exports a common usable field *and* forces unboundedly many counts at its same input remains open.
