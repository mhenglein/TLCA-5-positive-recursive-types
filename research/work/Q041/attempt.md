# One shared producer label gives an Fω typing

Q041 · 2026-12-05 · Q041 single-producer formalization · completed. Base
`69998c06c23a56f751f1c2849dac6b9684b4c3eb`.

## Exact result

`formal/Problem5/Work/Q041SingleProducer.lean` proves:

```lean
oneProducerFomega
  (scope : InScope 0 m)
  (h : OneProducer r [] m a) : Omega.Typable m
```

`OneProducer r g m a` is a checkable source-equation interface. It fixes every
literal lambda result to `r`, fixes every lambda binder to `input r`, and leaves
consumer/function classes arbitrary. The latter point is important: the proof
does not merge distinct consumer values.

## Proof route

1. `findNeutral` finds a lambda whose body has a variable head after a finite
   left application spine. `neutralWalk` records only output edges on that
   spine.
2. If that body value equals `r`, `neutralBodyNe` closes the path with the
   lambda's input edge and invokes Q038 `noOddCycle`.
3. Arrow injectivity makes every lambda body value equal to the selected
   neutral body value. The previous contradiction gives `Good`: no lambda has a
   lambda body, and a lambda cannot be both an application function and its
   lambda argument. The latter is the direct `r = arrow r b` contradiction.
4. `oneShape` assigns `arr neverLam neverLam` to literal lambdas and
   `neverLam` to all other syntax. `annotatedOfGood` builds a Q012 annotation;
   `annotatedTypable` turns it into an Fω typing.

## Raw-site bridge

`UniformSites r m v` recursively states that every actual lambda result site is
`r` in the Q038 `RawLaws` assignment. `oneProducerOfRaw` converts `RawLaws g m
v` plus `UniformSites r m v` into `OneProducer r g m (v .result)`. It derives
each binder as `input r` with arrow injectivity and the exported `inputArrow`
lemma. Together with Q038 `rawAssignment`, this is the intended interface for
the Q040 uniform extraction.

## Verification

From `formal/`:

```sh
lake build Problem5.Work.Q041SingleProducer
```

This passes under Lean 4.33.1. The file also checks `identityProducerFomega` and
rejects the nested-lambda control `λx.λy.y` under the one-producer hypothesis.

## Limits

This branch does not yet prove that Q040's six semantic labels always satisfy
`UniformSites`; it exposes the exact recursive bridge needed for that handoff.
The theorem is intentionally closed-term only, matching Q037's literal
capture-safe scope.

## Stronger target and cross-issue consequence

The integrated proof assigns each binder B=∀X.X, each literal lambda B→B, and every other result B. At a direct redex the argument cannot be a lambda. Otherwise a function at B instantiates to the required arrow. In an application with two closed children, both cannot continue indefinitely as applications. Induction finds a direct lambda applied to a lambda; this contradicts the shape restriction. Thus a closed one-producer term must itself be a lambda at B→B. The raw-site corollary produces two different values at explicit sites of each role in every assignment of a closed separator. See [the fixed-type and joint theorems](../../../formal/Problem5/Work/Q041TwoValues.lean).
