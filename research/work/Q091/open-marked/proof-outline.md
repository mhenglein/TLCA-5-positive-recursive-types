# Q091 open marked synthesis: proof outline

## Target

Extend the delayed marked derivation to an operand that can use the actual
enclosing term context. The result should type the same raw term in that
context, while retaining the ordinary package/prefix restriction at selected
graph labels.

## Invariant

`Marked` carries three pieces of proof-relevant demand data:

1. a list of Boolean protection flags aligned with the enclosing graph labels;
2. a graph-label context;
3. a natural pending-operand count.

The pending count follows syntax: an application gives its function one extra
pending operand, a zero-demand lambda has a zero-demand body, and a positive-
demand lambda has a body with one fewer pending operand. A positive-demand
lambda is therefore forced to use an unprotected binder. A protected binder is
only introduced in the zero-demand lambda case.

The actual environment maps each graph label to its real System-F declaration.
For every entry it records both:

* the ordinary selected-label condition: selected entries are package or
  prefix declarations;
* the protection condition: a protected selected entry is exactly
  `packageTy 0`.

The marked `supply` rule receives a value theorem relative to this actual
environment. It does not quantify over an arbitrary empty or unrelated term
context. The body extends the graph context with an unprotected prefix
declaration for the supplied binder. A parallel package-supply constructor
handles a directly packaged operand; its rank is independent of outside
pending demand.

## Induction

Use a `Pending` witness whose list length equals the `Marked` count. The
`synth` induction returns the usual `Ready` judgment. Variables consume the
actual environment declaration. Applications type the argument at zero
pending demand and prepend it to the function's pending witness. A supply
extends the environment, types the body under the shifted context, and replays
the actual operand with `spineReplay`.

For a zero-demand lambda, the selected-and-low case proves that its input
label is unselected by `Split.input`; it may therefore use the bottom package
declaration while the body is generalized to the required package result. In
the other case it also chooses the bottom declaration. For a positive-demand
lambda the protection flag is definitionally false, and the first pending
argument becomes the binder's actual declaration.

## Validation

Kernel-check `formal/Problem5/Work/Q091OpenMarked.lean`, then run
`git diff --check`. This module deliberately does not alter Q080 or shared
registries; the coordinator can later connect the public theorem to the
original-`Selected` pruning proof.
