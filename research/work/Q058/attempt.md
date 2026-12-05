# Attempt

Date / author / session: 5 December 2026 / Codex child `/root/conflict_induction`
Approach ID (`Axxx`): Q058 stream-let package interpretation
Base commit: `83fe1151c8b8a13d3e468a4cf3d7d0f4088c1825`
Branch: `codex/seven-stream-let`
Status: completed for the stated fragment; the unrestricted problem remains open

## Exact question

Can the literal nonlinear fixed-stream let

```text
λk s. (λx. b) u
```

be typed in System F after applying `K`, when `k:R→R`, `s:R`, `x:R`, the
producer `u` uses the real seed `s`, and the normal body `b` duplicates `x`?
Here `R = μX.(o→X)` and `K = λx z.x`.

## Assumptions and definitions

- `b` is beta-normal and has a positive typing under `[R,R,R→R]`.
- `u` is beta-normal and has a positive typing under `[R,R→R]`.
- The first entry in the body context is the fresh `x`; the second is the
  actual seed `s`; the third is `k`.
- Every other source declaration introduced by a lambda is interpreted at
  `B = ∀X:*.X`.
- The fresh `x` receives one shared package
  `∀T:*. B^(q+1) → T`, with `q = nodes u`.
- The target selector for `k` is
  `∀A:*. A → B → A`.

The exact cofinal invariant is stronger than an existential height:

```text
bound(q,x,k,m) ≤ n → SystemF m (B^n → T)
```

for every proper terminal `T`.  The syntax bound adds one for lambdas and
applications and charges `q+1` only for an occurrence of the marked `x`.
The real seed is interpreted at `B`, which is the zero-argument package
`∀T.T`; hence it can be instantiated to every finite tower.

## Method

`interpret` is a parallel structural induction on the positive derivation and
the beta-normal subject.  It tracks five source roles: ordinary neutral,
lambda, marked `x`, marked `k`, and a stream-tail neutral.  Fold and unfold
transport the finite source head view.

The marked `x` case uses the same target declaration at every occurrence.  A
bare occurrence is instantiated at a tower terminal; an application consumes
one `B` argument and instantiates the remaining package tail.  A marked `k`
application consumes a cofinal producer and returns one further `B` arrow.
The lambda and tail cases use exact arithmetic on the syntax bound, so the
terminal type remains arbitrary rather than being fixed to `B`.

The producer package is obtained by one `SystemF.gen` step at a fresh kind
variable.  Closedness of `B`, the selector, and the package makes the target
term context invariant under constructor renaming.

The checked concrete control is `Control.operator`, with

```text
b = λh w. h x (x w)
u = k s
```

so `x` is duplicated and the second use follows one stream elimination.  The
source derivations are `Control.bodyTyping` and `Control.producerTyping`.

## Result and evidence

**PASS for the fixed-stream normal let fragment.**  The formal module is
`formal/Problem5/Work/Q058StreamLet.lean`.

Main declarations:

- `nonlinearLetSeed`: target typing of the literal seeded let after K.
- `sourceNonlinearLetSeed`: positive source typing of the same literal.
- `Control.source`: positive typing of the nonlinear concrete control.
- `Control.target`: System F typing of its literal application to K.
- `boundLeNodes`: removes the numerical package premise by bounding a producer
  with no occurrence of the absent fresh marker by its node count.

Checks from `formal/`:

```text
lake build Problem5.Work.Q058StreamLet                         PASS
lake env leanchecker Problem5.Work.Q058StreamLet                PASS
git diff --check                                                PASS
rg -n 'sorry|admit|axiom' Problem5/Work/Q058StreamLet.lean       PASS (no matches)
```

The branch and exact commit are recorded in the #60 handoff.

## Limits

The proof does not establish the unrestricted #52 operator theorem.  It does
not cover beta-redexes inside `b` or `u`, arbitrary stream element types,
arbitrary outer contexts with several distinct recursive seeds, or all
iterated stream lets.  The original unseeded `λk.(λx.b)u` premise is also
vacuous for this atomic stream; the seeded theorem is the nonvacuous result.

## Next question

Extend the role interpreter to a second nested let whose producer may use the
first package, then test whether the exact syntax-bound invariant composes
without requiring a stronger target scheme than one shared package.
