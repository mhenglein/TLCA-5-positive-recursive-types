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

`peelSpineFresh` lifts the peel premise to a fresh constructor variable and
proves, for every `n`, that the original left-associated term
`r a ... a` has type `p (g^n X)`. The term context is
`[p X, D]`, with the fresh `X` at constructor index zero. Each application is
typed first as the unreduced application of the shifted peel lambda, then
transported through one ordinary beta step by the full F-omega subject
reduction theorem.

`pushTowerFresh` proves the corresponding result for `kestrel`. It types the
beta-normal tower

```text
X, lambda _.X, lambda _.lambda _.X, ...
```

at `p (f^n X)` in the context `[p X]`. `pushTowerLeading` proves that its
leading lambda count is exactly `n`.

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
