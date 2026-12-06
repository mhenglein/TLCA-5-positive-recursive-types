# Q103 operational spine lemmas

This module checks the two raw operational consequences needed by a proposed
single-family push/peel proof.

`step k p f` is the closed constructor type

```text
forall X : k. p X -> p (f X)
```

The hypotheses are exactly the Curry judgments for the two operators. The
push premise is

```text
HasType [] [] kestrel (step k p f)
```

and the peel premise is

```text
HasType [] [D] peel (step k p g)
```

where `D` is the repository's polymorphic identity type and
`peel = lambda r. r a`.

`peelSpineIn` is the ambient-context form. For any constructor context `d`,
captured term declaration `a`, unused term context `g₀`, and proof that
`a :: g₀` is well-kinded, it has the following shape:

```text
HasKind d p (k -> *)
HasKind d g (k -> k)
HasType d (a :: g₀) peel (step k p g)
Good d (a :: g₀)
------------------------------------------------------------
HasType (k :: d)
  (p X :: (a :: g₀).map rename succ)
  (peelSpine n)
  (p (g^n X))
```

Here `X` is the fresh type variable at constructor index zero. The previous
`peelSpineFresh` theorem remains as the closed-context wrapper. Each
application is typed first as the unreduced application of the shifted peel
lambda, then transported through one ordinary beta step by the full F-omega
subject reduction theorem.

`pushTowerIn` gives the corresponding result for `kestrel` in an arbitrary
ambient context and well-kinded unused term context:

```text
HasKind d p (k -> *)
HasKind d f (k -> k)
HasType d g₀ kestrel (step k p f)
Good d g₀
------------------------------------------------------------
HasType (k :: d)
  (p X :: g₀.map rename succ)
  (pushTower n)
  (p (f^n X))
```

The previous `pushTowerFresh` theorem remains as the empty-context wrapper.
The beta-normal tower is

```text
X, lambda _.X, lambda _.lambda _.X, ...
```

at `p (f^n X)` in the context `[p X]`. `pushTowerLeading` proves that its
leading lambda count is exactly `n`.

`pushTowerLeading` proves that its leading lambda count is exactly `n`.

These are conditional operational facts. They do not yet show that a single
family `p` and transitions `f,g` satisfying both premises exist or are
impossible. That remaining existence question is tracked in issue #105.

## Reproduction

From `formal/` run

```sh
lake build Problem5.Work.Q103JointOperations
lake env leanchecker Problem5.Work.Q103JointOperations
```

The module imports the existing constructor conversion and full subject
reduction proofs. It introduces no axioms or admitted declarations.

The two generalized theorems kernel-check with the repository's ordinary
`propext` and `Quot.sound` foundations only; they use no project-specific
axiom or `sorry`.
