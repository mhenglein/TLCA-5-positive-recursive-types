# Shared package for the direct one-conflict constructor

Q051, worker on issue #47, 5 December 2026. Base `ed69321b04392d69ed662a3ddbe8effbee63308a`.

## Exact result

For a predicate `S`, a rank `p`, and a term context whose selected entries
have type `packageTy p`, `packageSynthesize` proves the Q043 `Colored`
judgment remains typable in strict Curry System F.  It returns an ordinary
proper typing for every expression and a separate finite-spine typing for
every selected result.  The selected variable case opens its package at
`spine p`.  Lambda and application cases use the existing Q043 spine
construction.  The package rank therefore does not need to be zero.

`packageAtTail` is the cofinal form.  If `p + demand m ≤ n`, a selected
ordinary-colored expression has type `prefixTy n t` for every proper tail
`t`.  Its application case uses `packageSynthesize` for the argument, so the
result remains valid when selected declarations are package-valued.

For an exceptional lambda with selected result, selected binder and selected
body, while the body has ordinary `Colored` structure,
`exceptionalLambda` gives the lambda type

```text
packageTy p → spine q
```

`exceptionalLambdaAtTail` gives the stronger type
`packageTy p → prefixTy n t` under the same demand bound, with q finite in the first statement.  It extends the context with the package declaration and
uses the selected-body derivation.  `Control.closedExceptional` wraps a
literal body with two repeated uses of the selected binder.  The inner lambda has one raw `Counted` conflict in its supplied coloring. This particular control contains direct self-application and supplies no positive graph witness. The separate [graph control](uniform-input.md) is source-positive and checks the quotient.

## Formal evidence

Run from `formal/`:

```sh
lake build Problem5.Work.Q051ConflictPackages
lake env leanchecker Problem5.Work.Q051ConflictPackages
```

Both pass on the worker branch.  The named declarations use only the
repository's allowed logical axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## What this does not prove

The result handles one exceptional lambda whose body is already ordinary
colored.  It does not yet derive that structure from an arbitrary positive
quotient graph with one conflict.  In particular, the no-return theorem still
needs to order selected output components and prove that every incoming
argument can use one rank.  A recursive or lower-than-threshold demand could
fall outside this direct package construction.

## Next test

Construct a graph-indexed induction over the selected output edges.  At the
exceptional input, assign `packageTy p`.  For each reachable selected output,
use `packageSynthesize` at a rank at least the maximum incoming head demand.
The Q045 no-return lemma should prevent the selected output walk from feeding
back into the exceptional input.  If that induction cannot be stated without
requiring a second package for a cyclic selected component, preserve the
smallest literal graph as a counterexample to the proposed all-graph claim.
