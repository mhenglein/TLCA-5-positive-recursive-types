# Rebuilding selected head redexes

## Checked result

The generic target lemmas in `Q082RebuildValues.lean` type a head redex on the
unchanged syntax.

```lean
erasedRedexValue
forwardedRedexValue
```

`erasedRedexValue` assigns an arbitrary proper type to an unused binder. It
requires a uniform target typing of the body and one target typing of the
argument. `forwardedRedexValue` assigns one fixed proper type to the binder and
types the body under that declaration. Both lemmas preserve the literal
application `(λz.b) u`.

The module instantiates both lemmas for the two genuine two-conflict controls
from Q082. The unchanged subjects are

```text
λa.(λx.x a) ((λz.I) K)
λa.(λx.x a) ((λz h.h z) I)
```

The module proves positive source typings and strict System F typings for both
subjects. The target derivations use `P = ∀X.X → X`, with the forwarding case
using `(P → P) → P` for the inner result. The graph script independently checks
that both controls are simple-source, selected, and have exactly two conflict
classes with one directed link.

## Commands

From `formal/`:

```text
lake build Problem5.Work.Q082RebuildValues
lake env leanchecker Problem5.Work.Q082RebuildValues
```

From the repository root:

```text
python3.12 -E -B research/work/Q082/head-redex/controls.py
```

## Scope and remaining gap

The generic lemmas isolate target-side reconstruction once body and argument
types are supplied. They do not derive those typings from the positive graph,
and they do not provide the `PackageCaller` and route premises required by
`Q080DelayedOriginal.delayedOriginal` for an arbitrary surrounding client.
The two controls therefore remain controls rather than a universal theorem.
The unresolved graph obligation is to show that a selected head-redex supplier
has a suitable package route, or to prove a different invariant that reconstructs
the outer redex without that route.

The result rules out the idea that the first two head-redex controls are
counterexamples. It also gives a reusable proof boundary for any future
head-redex argument whose body and operand can be typed uniformly.
