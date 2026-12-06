# Q091 open marked synthesis: checked result

## Result

`formal/Problem5/Work/Q091OpenMarked.lean` defines a new relation
`Problem5.Work.Q091OpenMarked.Marked` and proves its public theorem
`Problem5.Work.Q091OpenMarked.typing`.

The relation is indexed by:

* `protect : List Bool`, aligned with the enclosing graph labels;
* `g : List V`, the graph-label context;
* `n : Nat`, the exact number of pending operands;
* the raw term and its result label.

Its `supply` constructor has independent indices for the outside pending
count and the supplied prefix rank. A parallel `supplyPackage` constructor
handles a directly packaged operand, including `packageTy 1`, without
pretending that its package rank is an outside pending count. The value
premises are environment-indexed:

```lean
(∀ {d e}, Env edges prod use sel protect d g e →
  SystemF d e u (prefixTy rank t))
```

and, for the direct package branch, `SystemF d e u (packageTy rank)`.

It therefore permits a captured operand to use the declarations actually
present in `e`; it does not require a context-independent derivation under
every `g`.

`Env` retains the ordinary Q080 selected-label restriction and adds:

```lean
protect[i]? = some true → sel v → t = packageTy 0
```

Positive-demand lambdas use the `lamSucc` constructor, whose binder flag is
definitionally `false`. Protected binders occur only through `lamZero`.
The synthesis proof uses the exact pending-list length to drive the same
package/prefix replay as Q080. A zero-demand selected-and-low lambda proves
its input label unselected from `Split.input`, then uses the generalized
package branch; the remaining zero-demand case uses `packageTy 0`.

The controlled `closedTyping` theorem closes the actual context with bottom
packages when the protection list is empty. It does not claim that an
arbitrary open operand has a context-independent type; its `supply` premises
remain environment-indexed.

## Validation

On branch `codex/q091-open-marked`, based at `750d526`:

```text
lake env lean formal/Problem5/Work/Q091OpenMarked.lean  PASS
```

No shared files, registries, or old Q080 modules were changed.

## Limits

This module does not construct the environment-indexed value theorem for a
particular captured supplier. A coordinator must instantiate the `supply`
premise using the real enclosing declarations, likely through Q081 finite
argument synthesis. It also does not modify the original-`Selected` pruning
proof; the two components compose at the `sel` parameter of `Marked` and
`Env`.
