# Q109 callback origin

## Result

`formal/Problem5/Work/Q109CallbackOrigin.lean` records the common declaration
that the two calls of the held callback share.  The result is deliberately
independent of the surrounding term context and of the two constructor
instantiations.

The raw held shape is:

```text
capturedBody = g (K (g (g y)))
sharingBody  = (f (λr.r v)) ((f K) x)
held         = λ_.λ_.((λsharingBody) (λ_.λcapturedBody))
```

The actual shifted argument is retained as
`.lam (.app (.var 0) (.var 3))`; it is not identified with the closed
`Q055PushPeel.peel` term.

## Checked interfaces

- `lambdaOrigin` inverts every typed lambda through `gen`, `inst`, and
  `conv`.  It returns a body declaration `a`, body typing under `a :: g`, a
  `Good` context, and the complete leading-universal telescope.
- `WellSub d d' s` is the well-kinded constructor substitution predicate.
- `View d a d' u` means that `u` is reached from the single source declaration
  `a` after a well-kinded substitution and an `Elim` path.  `viewLift` proves
  that the same source declaration survives a fresh constructor binder.
- `appInputsAt` carries one `View` witness through application inversion.
  The `gen` branch lifts the witness; `inst` and `conv` preserve it.
- `CallOrigin seedKinds seed term` packages an independently typed argument,
  its local declaration, and an `Ordered` path from that declaration to the
  exposed arrow, together with the `View` from the common source declaration.
- `sharedCallsAt` proves both calls in `sharingBody` have `CallOrigin` with the
  same `(seedKinds, seed)`.
- `callbackBodyCalls` specializes `lambdaOrigin` and `sharedCallsAt`: a typed
  callback lambda yields one declaration and both independent call origins.
- `heldTypableOrigin` performs the complete syntax connection from
  `Omega.Typable held`.  It descends both outer lambdas, inverts the remaining
  application at one exact arrow, and returns the captured operand typing plus
  both `CallOrigin d t …` witnesses for the same operand declaration `t`.

The remaining bridge from the callback's captured-lambda type to explicit
`A.subst σ+` and `A.subst σ−` endpoint types is intentionally left to the
Q109 shared-domain/telescope module.  `CallOrigin` exposes precisely the
`View` and `Ordered` premises needed for that bridge.

## Evidence

From `formal/`:

```sh
lake build Problem5.Work.Q109CallbackOrigin
lake env leanchecker Problem5.Work.Q109CallbackOrigin
```

Both checks pass on the branch commit containing this note and module.  The
module imports only existing checked calculus and telescope interfaces; it
does not alter registries, generated indexes, or the axiom audit.

## Scope and next use

The theorem is an inversion result, not yet the complete Problem 5 proof.  The
receiving Q109 proof should use `heldTypableOrigin` to obtain the same source
declaration for K and the shifted peel, then specialize each `CallOrigin`
through its independent `View` witness before applying the arity contradiction.
