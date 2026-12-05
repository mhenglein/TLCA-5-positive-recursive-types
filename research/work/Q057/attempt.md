# Every simple stream element has a fixed target interpretation

Q057, translation chat, 5 December 2026. Base `ed69321b04392d69ed662a3ddbe8effbee63308a`. Kernel-checked proof, pending independent review. [Outline](proof-outline.md) · [Lean module](../../../formal/Problem5/Work/Q057SimpleStream.lean)

## Statement

Let D be any finite simple type built from freely indexed atoms and arrows, of arbitrary order. Let R=μX.(D→X), using Q014's `streamCode D` so atom indices shift correctly under μ. Write U=D→R, I=λx.x, K=λx z.x, B=∀X:*.X, and P=∀X:*.X→X. Define E(o)=B at every atom and E(A→C)=E(A)→E(C).

Fix any raw β-normal H and any positive type a. From [] ⊢pos H:(R→R)→a, Lean constructs a proper System F type T and both judgments

```text
[];[] ⊢F H   : (∀A:*. A→E(D)→A) → T
[];[] ⊢F H K : T.
```

T is existential. The input declaration depends only on D. H need not have a separate ordinary typing, its parameter can occur any number of times, and other source types may contain arbitrary valid positive recursion. The proof types the literal application. Since K inhabits this declaration, it is a cycle-free input in Q050's sense. [`normalClient`, `normalEscapes`](../../../formal/Problem5/Work/Q057SimpleStream.lean) · [All-input criterion](../../../formal/Problem5/Work/Q050CycleConsumer.lean)

## Derivation

Take a well-scoped term with a positive derivation in a shared source context. A *head view* follows finitely many outer μ unfoldings until an atom or an arrow is exposed. It leaves the children of the resulting arrow untouched. Such a view, when it exists, is unique. For R it is U. A simple type cannot be U or expose U, since the codomain of U has a literal μ. This comparison uses the source type, retaining its atom indices. Distinct simple types may have the same target interpretation.

Construct target derivations by induction on the source rules, assuming the raw term is β-normal. In the shared context each source binder receives one target declaration. An ordinary binder may be given B. A binder used at simple type A may instead be given E(A). A stream endomorphism parameter can take the displayed selector. The proof also admits the two shared identity declarations described below.

Write T₀=B and Tⱼ₊₁=E(D)→Tⱼ. A term is *cofinal* when, for every n, it has type Tⱼ for some j≥n in the same target context. A neutral head with declaration B can instantiate to any proper type. The following clauses describe the induction invariant.

- A variable fixed at simple type A reads E(A). When A=A₁→A₂ and the head is applied, type the actual operand at E(A₁). The application returns E(A₂). Arbitrarily many uses of an arrow-valued variable therefore share its original declaration.
- To check a lambda at E(A₁→A₂), give its bound variable E(A₁) and check the body at E(A₂). A lambda at R exposes source domain D and result R. Bind its parameter at E(D), take a cofinal body derivation and add one arrow. An ordinary lambda always has some type by choosing B for its binder.
- For k u with k:R→R, u:R is cofinal. At any available Tⱼ for u, instantiate k at Tⱼ. The result has type E(D)→Tⱼ. For another argument v on this spine, the source arrow has exposed domain D, so v gets E(D). Request a tower at least one longer and consume one level.
- At an ordinary flexible head, first type the operand, then request the precise arrow to the desired result. A lambda in function position is excluded by β-normality. At source fold or unfold, transport the facts about finite head views. This step assumes no global termination of source type unfolding.

Every term in the induction has some target type, every term exposing a simple type A can take E(A), and every term exposing U is cofinal. In the lambda case, the induction permits a fresh derivation under the chosen binder declaration for each requirement. Each constructed derivation uses one shared context at every application. Closing the construction at H exposes λk.b and gives k the selector. Two lambda rules and generalization type K at that selector. [`Info`, `Entry`, `atSimple`, `atStream`, `interpret`, `kSelector`](../../../formal/Problem5/Work/Q057SimpleStream.lean)

## The two casts in #16

Give the fold parameter source type U→R, and the unfold parameter R→U. Their domains and codomains all expose the same head U. Give each parameter the closed target declaration P. When one is applied, its actual operand is cofinal. Instantiate P at the available Tⱼ to give the parameter type Tⱼ→Tⱼ. This passes through the very same tower, even with nested calls and different instantiations at other occurrences.

Therefore, whenever b is β-normal and H=λup down.b has the positive type (U→R)→(R→U)→a, there is some proper T with H:P→P→T and H I I:T in System F. There is no bound on either parameter's uses. Here up and down are the *identity casts* for folding and unfolding. The K theorem separately treats the stream operation that adds an argument. [`normalCastClient`](../../../formal/Problem5/Work/Q057SimpleStream.lean)

The test applies directly to a **closed source certificate** `Q016Identity.Typed [] c a`. Suppose every call in c uses this stream's recursive body. Fill its call sites with bound variables for the two directions (fold at index 1, unfold at index 0, shifted under intervening binders). If the resulting `c.fill 0 2 slotIndex` is β-normal, then the literal source subject `c.erase` is Fω-typable. Q016 supplies the ordinary typed head λup down.body; the cast theorem types its two-identity application in System F. Embedding and checked Fω subject reduction along Q016's actual β reconstruction give the conclusion for the erased subject. Thus a one-body separator would have to fail this normality test on **every** applicable certificate. The conclusion for the erased subject in Lean is Fω typability. [`normalFilling`](../../../formal/Problem5/Work/Q057SimpleStream.lean) · [Q016 slot assignment and recovery](../../../formal/Problem5/Work/Q016Identity.lean) · [One-stream question](../../questions/Q014.md)

## Controls and limits

1. **Higher-order element.** Let D=(o→o)→o. The literal H is λk r x.(k (λd.r (λf.d (λv.f v)))) (λf.f x). Its positive type in Q014's single-stream calculus is (R→R)→R→o→R. The proof folds the first supplied stream lambda, unfolds r before applying it, and unfolds the result of k's call. The stream-bound d actually consumes the function λv.f v. The final operand λf.f x takes E(D), and has no Fω typing at B in any environment: its leading lambda exceeds B's zero-arrow bound. This is precisely where the atomic-domain flexibility argument would fail. [`Control.highSource`, `highTarget`, `finalArgNotBottom`](../../../formal/Problem5/Work/Q057SimpleStream.lean)
2. **Nonnormal erasure.** At the same D, let c=λr u.(down (up (λx.r))) u, writing up and down for the source cast calls. Its erased subject λr u.(λx.r) u contains a β-redex. Its shared two-variable filling is normal. Lean checks the one-body source derivation, normality of the filling, failure of normality of the erasure, and target typability of that literal erasure. [`Control.nonnormalErasure`](../../../formal/Problem5/Work/Q057SimpleStream.lean)
3. **Open frontier.** A nonnormal H may put a lambda in function position; normalizing H and typing the result does not supply a typing of the original H K. Likewise, the normal-filling theorem does not cover an arbitrary one-body certificate. Whether all positive terms with one stream cycle admit an Fω typing remains **UNKNOWN**. A next test is a closed one-stream certificate whose filling retains a duplicating application redex and whose function type does not expose D→R. Can its erased subject still be typed without adding a cast from another recursive body?

No finite search enters these statements. From the repository root run `python3.11 scripts/check.py` and `python3.11 scripts/check_formal.py`. From `formal/` run `lake build Problem5.Work.Q057SimpleStream` and `lake env leanchecker Problem5.Work.Q057SimpleStream`. The handoff records the separate module axiom readback.
