# Q052 exact K-domain interface

Coordinator handoff, 5 December 2026. Base `ed69321`.

## Target

Characterize arbitrary Fω typings of the literal closed term `K = λx.λz.x`.
The useful first step is a generation theorem for any target already exposed
as an arrow.

## Exact kernel result

`formal/Problem5/Work/Q052KDomain.lean` now proves the complete arbitrary-kind
spectrum. The constructor predicates are:

```text
accepts d N
bodyAccepts d A B
tailAccepts d A C D
```

They strip outer universals, retain the first domain `A`, require the second
lambda's result to expose an arrow `C → D`, weaken `A` and `C` through the
remaining universals, and finish with
`IdentitySpectrum.outputInstances d A D`. No raw term typing occurs in these
predicates.

`normalK` proves the exact equivalence on a constructor normal form:

```text
HasType d [] K N ↔ accepts d N
```

`spectrum` lifts this across constructor conversion and normalization:

```text
HasType d [] K U ↔ admissible d U
```

The proof uses `IdentitySpectrum.freshUniversal`, Q027's `lambdaBody`, a
local copy of the Q047 singleton-context argument, and its converse
`insertHeadVar`. `variableInstancesK` re-establishes the private
IdentitySpectrum variable lemma using `Elim` and `outputInstances`.

The earlier `arrowView`/`arrowIntro` generation interface remains in the same
module. `commonKIff` and `noCommonKIff` compose the spectrum with any closed
operator `H`, replacing the K typing premise with the constructor-only
`admissible` premise. `positiveControl`, `negativeControl`, and
`positiveCommonControl` are checked controls; `negativeEndomorphism` reuses
Q049's independent no-cycle theorem.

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

The spectrum does not claim that failure of K at a domain implies a cycle.
The coordinator's Q056 rank theorem supplies the separate cycle-free,
target-inhabited counterdomain. The next integration step is to import
`spectrum`/`commonKIff` into the Q052 application criterion and combine it with
that rank result.
