# K supplier reconstruction

## Result

The Lean module `formal/Problem5/Work/Q078Kestrel.lean` proves the K-specific
extension of #69:

```text
Q078Kestrel.kestrelOriginal
```

For every context `c`, body `b`, and type `ty`, assume

```text
Positive.HasType [] (c.fill (redex b Term.kestrel)) ty
Q073Reduction.AtMostTwo (c.fill (redex b Term.kestrel))
Selected (c.fill (redex b Term.kestrel)) (operand c b Term.kestrel)
```

The theorem then constructs a proper strict System-F type for the unchanged
whole term `c.fill (redex b Term.kestrel)`. The context is arbitrary, so bare
K uses may occur in `b` or anywhere around the distinguished redex. No guard
on those uses is assumed.

## Shared K interface

The declaration uses

```text
kestrelScheme = ∀R:*. R → ∀Y:*. Y → R
```

`kestrelAtScheme` checks the literal K in this scheme. The scheme is stable
under kind extension and proper in every kind context. `kestrelCall` performs
the package step directly: generalize at a fresh result type, open the
operand package at that type, instantiate K's first quantifier at the package
prefix, and apply. The result is a package with one additional slot.

This gives the `PackageCaller` required by
`Q078IdentityOriginal.supplierOriginal`, without changing the source term or
requiring a reduction of the redex.

## Residual K graph

The proof replays canonical raw-term laws in the surrounding context. For the
literal K argument, the two producer edges are retained explicitly:

```text
K result ──(outer lambda)──> K binder, K inner-lambda result
K inner-lambda result ──(inner lambda)──> K inner binder, K body result
```

The variable law identifies `K binder` with `K body result`. Thus the graph
has the exact one-way shape needed by `kestrelFirstInput`: selection at the K
result propagates through the two producer edges, and functionality makes the
first selected input the low endpoint. The proof derives this from `Laws`,
not from a finite graph enumeration.

Both K producer sites are shown distinct from the distinguished redex head.
`Q075RedexSites.redexClass` reduces any hypothetical equality to a site
equality, and injectivity of `Q076Contraction.slot` contradicts the different
context positions. Therefore the residual producer predicate is exactly
`Producer v ∧ v ≠ redexHead` for both K lambdas.

## Checks

From `formal/`:

```sh
lake build Problem5.Work.Q078Kestrel
lake env leanchecker Problem5.Work.Q078Kestrel
```

Both checks pass on base `782ef8a86bc1512537198e22a6dec09a145ad609`.

The existing unrestricted-K graph controls also replay successfully after
building their Lean boundary module:

```sh
lake build Problem5.Work.Q068OneWayBoundary
python3.12 -E -B research/work/Q068/one-way/controls.py --lean
```

The replay reports the identity collector, guarded K, bare K, and expanded
controls with the expected nine-class/two-conflict one-way pattern for the
first three and no conflicts for the expanded term.

## Boundary

This is a K-specific supplier theorem. It does not claim that an arbitrary
closed supplier can use the same scheme, and it does not remove the selected
operand or `AtMostTwo` hypotheses. The graph interface is isolated in
`kestrelFirstInput`; the translation/typing argument remains in
`Q078IdentityOriginal.supplierOriginal`.

The integrated proof reuses the common head-route theorem. Its `kestrelCall` exposes the exact n+1 rank, and `kestrelOriginal` applies it to the original client. [Integrated module](../../../../formal/Problem5/Work/Q078Kestrel.lean)
