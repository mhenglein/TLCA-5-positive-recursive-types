# Q052 exact K-domain interface

Coordinator handoff, 5 December 2026. Base `ed69321`.

## Target

Characterize arbitrary Fω typings of the literal closed term `K = λx.λz.x`.
The useful first step is a generation theorem for any target already exposed
as an arrow.

## Kernel result

`formal/Problem5/Work/Q052KDomain.lean` proves `arrowView` and `arrowIntro`.
For every kind context and every judgment `K : A → B`, the lambda-generation
view exposes a declaration `P` for the outer binder, a converted domain
`A ≃ P`, a literal typing of `λz.x` under `x:P`, and `B ≃ Q` for the remaining
lambda's type `Q`. The converse reconstructs `K : A → C` from a body typing at
`B` and a final constructor conversion. The principal polymorphic K scheme is
also checked.

The proof is independent of constructor rank. It uses Q015's `lambdaView`,
which peels generalization and instantiation before exposing an arrow. The
outer all branch is impossible because the requested type is an arrow. The
result is therefore a direct interface for future domain classification.

## Verification

From `formal/`:

```sh
lake build Problem5.Work.Q052KDomain
lake env leanchecker Problem5.Work.Q052KDomain
```

Both checks pass locally with Lean 4.33.1. The worker branch is
`codex/seven-k-spectrum`.

## Limits and next step

`arrowView` leaves the second lambda as a literal typing. It does not yet
classify the arbitrary constructor type `Q` or prove that failure of K at a
domain implies a cycle. The coordinator's Q056 rank theorem supplies a
separate cycle-free target-inhabited domain to test against this interface.
