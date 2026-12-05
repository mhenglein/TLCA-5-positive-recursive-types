# One supplied K and the fixed stream

Q054, issue #55. Translation chat, 5 December 2026. Base `ed69321b04392d69ed662a3ddbe8effbee63308a`. Kernel-checked results, pending independent review. [Proof outline](proof-outline.md) · [Lean module](../../../formal/Problem5/Work/Q054KCompleteness.lean)

## Representation of each source subject

Fix I=λx.x and K=λx z.x, with applications associated to the left. Write F₀(h)=h and Fₙ₊₁(h)=Fₙ(h) I. Define the literal operator

```text
Hₙ(h) = λk.Fₙ((k h) I).
```

The implementation uses the definitionally corresponding identity list from Q031.client with one extra element; `feedExtra` proves the equality. For every closed raw h, Hₙ(h) K reduces in three β contractions to Fₙ(h). First supply K, then contract K h to λz.h, then discard the first I. All three steps keep the other n arguments in place. Closedness of h justifies the two binder shifts. [`recovers`](../../../formal/Problem5/Work/Q054KCompleteness.lean)

For each positive derivation Γ ⊢ M:a in a valid term context, `represent` gives a finite slot list, a positive result type, and a closed β-normal h with an ordinary derivation at the slot telescope s. Its H K β-reduces to M with Γ abstracted, or to M itself when Γ is empty. The construction closes Γ, extracts Q016's identity slots, and uses Q029's guarded client to keep the abstracted head normal. Every slot in that head has a bound variable. Q016's recovery gives Fₙ(h) →* closure(M). No assuming or detecting separation is needed for this per-derivation result. [`represent`](../../../formal/Problem5/Work/Q054KCompleteness.lean) · [Q016 recovery](../../../formal/Problem5/Work/Q016Identity.lean) · [Q029 protection](../../../formal/Problem5/Work/Q029NormalSpine.lean)

Since the only occurrence of k is its call on h, H is normal and uses its outer parameter exactly once. Q031 gives an ordinary derivation, then replaces opaque recursive types by ordinary atoms throughout that derivation to produce a simple typing using just atoms and arrows. In the *positive* derivation choose k:s→(o→o)→s, with o a free type atom. Then h:s, I:o→o, and (k h) I:s. Each subsequent I consumes its original cast slot at the positive identity type for that slot. The literal K itself types at s→(o→o)→s by two ordinary lambda rules. [`sourceApplication`, `complete`](../../../formal/Problem5/Work/Q054KCompleteness.lean) · [Q031 simple typing and occurrence count](../../../formal/Problem5/Work/Q031FixedObserver.lean)

It follows that separation is equivalent to the existence of such an H K with a positive typing and no Fω typing in any valid context. Forward, a target typing of the representation would type the closure of M by subject reduction and hence M by opening the closure. Reverse, the exhibited H K is itself a separator. This is a representation by reduction; the original subject need not have application syntax. The simple derivation of H may give k a different domain from the positive derivation.

## One fixed target input at the original result type

Let P=∀X:*.X→X and S=∀A:*.A→P→A. For every closed h, every n, every Fω kind context Δ, every well-kinded term context Γ and every result type T, the following are equivalent.

1. Δ;Γ ⊢ Fₙ(h):T.
2. Δ;Γ ⊢ Hₙ(h):S→T.
3. Δ;Γ ⊢ Hₙ(h) K:T.

To reconstruct the arrow in (2), take the given derivation of (1) and put k:S in scope. Wherever the head h is assigned U, instantiate k at U and use I:P. This gives (k h) I:U in that same local environment. Replay all applications, generalizations, instantiations and conversions above the head. The closed declaration S is invariant when the kind context is shifted. Thus even a U mentioning a fresh constructor is instantiated at the actual occurrence. For (2)⇒(3), K:S. For (3)⇒(1), use the three contractions. With existential typability and a closed subject, the single empty-context arrow test Hₙ(h):S→T for some T suffices. [`fixedInput`, `sameResult`, `targetIff`](../../../formal/Problem5/Work/Q054KCompleteness.lean)

## Why the template cannot use the prescribed stream

Fix R=μX.(o→X), exactly the Q049 stream with atomic o. The source gives K:R→R by folding λz.x once. However, no Hₙ(h) can have positive type (R→R)→a, for any n,h,a or ambient term context. With k:R→R the first application k h has result R. To consume the following literal I, that result must expose an arrow. The only possible arrow is o→R, forcing I:o. A lambda has no positive typing whose head unfolds to the bare atom o. The proof inverts the actual fold/unfold rules, including at applications above the offending occurrence. It does not assume h is closed, normal, or a separator. [`FixedStream.templateRejected`](../../../formal/Problem5/Work/Q054KCompleteness.lean) · [Q049 stream derivation](../../../formal/Problem5/Work/Q049KCycle.lean)

## Every normal fixed-stream operator admits K in System F

**Theorem.** For every raw H and positive type a, if H is β-normal and [] ⊢pos H:(R→R)→a, there is a proper System F type T such that

```text
[];[] ⊢F H   : S⊥ → T
[];[] ⊢F H K : T
S⊥ = ∀A:*. A → ⊥ → A,     ⊥ = ∀X:*. X.
```

There is no assumption on how often H uses its parameter, on simple typability, or on recursive types elsewhere in the source derivation. The type T is existential and S⊥ is fixed across all operators. [`FixedStream.normalClient`](../../../formal/Problem5/Work/Q054KCompleteness.lean)

Closedness and normality expose a literal H=λk.b. Arrow inversion puts k:R→R in b's source context. In the target context give k the declaration S⊥, and give every other binder ⊥. Write T₀=⊥ and Tⱼ₊₁=⊥→Tⱼ. A *cofinal* term has a derivation at some Tⱼ with j≥n for each n. A *flexible* term can be assigned any proper System F type.

Follow the left spine of each application in the normal body. The induction maintains these four cases.

| Literal form | Source fact | Target derivation |
|---|---|---|
| Lambda | Its type exposes an arrow. | Give its binder ⊥. If the source arrow is o→R, its body is at R and is cofinal. Prepending the binder makes the lambda cofinal. |
| Neutral headed by a variable other than k | Each operand has a typing. | The head variable instantiates from ⊥. At each application, request the arrow from the actual argument type to any desired result. The term stays flexible. |
| Bare k | Its source type exposes R→R. | Use its fixed declaration S⊥. |
| k with one or more arguments | Its result exposes o→R. | For k u, the source argument is at R and cofinal. Instantiate k at a tower available for u; the application adds one ⊥ arrow. For any further argument v, the source requires v:o. Such a term must be flexible: neither a lambda, bare k nor a k-headed application can expose the bare atom o. Type v at ⊥ and consume one arrow from a tower chosen at least one level higher. |

In particular every normal term whose source type exposes o→R is cofinal. A bare k cannot have this view since R and the atom o are syntactically distinct. Every normal term also has some target type, so there is always a derivation for the operands of an ordinary neutral head. A syntactic lambda in function position is excluded by normality, while its arguments can contain arbitrarily many applications of k. At a fold or unfold the same finite head views are available on either side. This follows from the deterministic head-unfolding judgment `View`; no general termination of positive-type unfolding is needed.

K:S⊥ discharges the literal application. By Q050's `rejectsK`, this exhibited input cannot be a cycle domain. Thus `ForcesCycle H` fails on every normal positive operator at the fixed stream input. Any successful #52 operator must contain a β-redex inside H. Typing H's normal form alone cannot settle its unreduced application. [`FixedStream.normalEscapes`](../../../formal/Problem5/Work/Q054KCompleteness.lean) · [Q050 all-input criterion](../../../formal/Problem5/Work/Q050CycleConsumer.lean)

## Controls, limits and next test

- With zero slots and h=I, H₀(I) K has target type P. With Q031's closed normal badHead and two slots, the representation reduces to a term with no Fω typing, established by Q028's W W obstruction. This second control supplies no positive typing. [`controls`](../../../formal/Problem5/Work/Q054KCompleteness.lean)
- The normal Church numeral two uses k twice and accepts R→R positively. Its literal application 2 K has a checked System F typing by the stream theorem. The operator 2 2 in the published 22K is an application redex, outside this normal-operator theorem. [`FixedStream.twiceControl`](../../../formal/Problem5/Work/Q054KCompleteness.lean) · [Published controls](../../problem.md)
- **Scope for #52 and #53.** The representation supplies an ordinary simple typing of H, without requiring k to have simple type o→o. The fixed-stream exemption applies even when the rest of a normal H uses other positive recursive types. It uses the atomic domain of the specified R; a stream whose element type itself is an arrow is a different question.
- **UNKNOWN.** No separating term is exhibited. The fixed-stream question for nonnormal H remains open. A precise next test is a source-typed H whose internal β-redex duplicates its argument: determine whether H's exhibited normal-form System F input survives expansion at that redex. Q039 already covers single-use expansion. [Q039 expansion](../../questions/Q039.md)

All results are proved without a finite search. From the root run `python3.11 scripts/check.py` and `python3.11 scripts/check_formal.py`. From `formal/` run `lake build Problem5.Work.Q054KCompleteness` and `lake env leanchecker Problem5.Work.Q054KCompleteness`. The issue handoff records the separate axiom readback for this work module.
