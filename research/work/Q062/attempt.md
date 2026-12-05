# Q062: demand-driven one-conflict package

Date: 2026-12-05. Worker branch: `codex/q062-one-conflict-demand`, based on
integration commit `7fb0605`. Parent issue: [#67](https://github.com/mhenglein/positive-recursive-types/issues/67).

## Result

The uniform package used by Q051 is stronger than necessary. It can create a
fake self-demand: every selected outer declaration is assigned
`packageTy p`, even though only the exceptional lambda's binder needs that
package. Q062 formalizes a hybrid context:

```text
the distinguished binder at index j : packageTy p
every other selected declaration  : spine 0
every unselected declaration     : any proper type
```

The distinguished index is incremented under lambdas, so the construction
survives arbitrary nested ordinary selected lambdas and constructor
generalization.

## Checked theorems

[`Q062OneConflict.lean`](../../../formal/Problem5/Work/Q062OneConflict.lean)
proves:

- `hybridSynthesize`: every ordinary `Colored` body has an ordinary target
  type, and every selected result also has a finite `spine` target;
- `hybridAtTail`: a selected body has `prefixTy n t` whenever
  `p + demand body ≤ n`;
- `exceptionalHybridAtTail`: with outer `Inputs` declarations, the exceptional
  binder alone may be assigned `packageTy p` while the body is typed at the
  requested prefix;
- `exceptionalHybridLambda`: the exceptional lambda has target type
  `packageTy p → prefixTy n t` under the same finite demand bound;
- `Control.repeatedExceptionalBinder`: the body `x x` is typed with repeated
  uses of the exceptional binder, giving a concrete target control.

The same file also defines `TypedArgs`, `consumeArgs`, `bottomVariableArgs`,
and `packageVariableArgs`. These are the pending-spine interface for the graph
proof: a bottom variable accepts any finite list of independently typed
operands and any result spine; a package variable accepts the same list after
its package prefix is long enough. This avoids forcing one global target type
for all future uses of a high variable.

The earlier `finitePackageRankAtLeast` theorem also shows that finitely many
selected requests in package-valued contexts have one common rank after their
demands are known. For the hybrid route, outer selected requests instead use
Q048's `packaged` theorem with ordinary `Inputs`; choose `p` above the finite
maximum demand, then pass those terms to the exceptional binder at exactly
`packageTy p`. No outer selected declaration is recursively forced to use the
same package.

## Verification

From `formal/`:

```sh
lake build Problem5.Work.Q062OneConflict
lake env leanchecker Problem5.Work.Q062OneConflict
```

Both commands pass.

## Remaining graph obligation

This is a bridge, not yet the full #47 theorem. The graph proof must still
show that the one-conflict low/output partition supplies:

1. an `Inputs` context for every incoming low argument;
2. an ordinary `Colored` body after removing the one exceptional lambda; and
3. a finite pending-spine induction for selected applications, including
   variable-headed calls and captured closures.

The useful invariant is now explicit: high variables inherit `spine 0` and
can be instantiated independently; low results remain low along output edges;
only the exceptional binder gets the package chosen from the finite actual
argument demands. The remaining circularity is therefore graph-to-`Inputs`,
not package rank selection.
