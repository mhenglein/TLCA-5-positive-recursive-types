# Q117 rebinding target

## Result

`formal/Problem5/Work/Q117RebindingOmega.lean` kernel-checks an unrestricted
Fω typing for the first graph-positive binder-removal term. It is therefore a
target-typable control, not a separator.

The public theorem is:

```lean
Q117RebindingOmega.typable : Omega.Typable Q117RebindingOmega.subject
```

The subject has exactly 23 syntax nodes:

```text
λa.(λf.f (f (a (f (λx.x)))))
       (λg.λy.g (λz.g (g y)))
```

Its raw de Bruijn encoding is row 4 of `/tmp/q117-binder-removals.jsonl`:

```text
["lam", ["app", ["lam", ["app", 0,
  ["app", 0, ["app", 1, ["app", 0, ["lam", 0]]]]]],
  ["lam", ["lam", ["app", 1,
    ["lam", ["app", 2, ["app", 2, 1]]]]]]]]
```

The JSON export labels this row `positive_recursive` and records the graph
path `[0, 0, 0, 1]`. The Lean definition is independently checked by
`subject_size : nodes subject = 23`.

## Fω construction

Use the closed type `B = ∀X.X` as the constant constructor value. For a
constructor `T : * → *`, define

```text
G(T) = ∀X. X → T X
H(T) = ∀Y. Y → T (B → T (T Y))
F    = ∀T:*→*. G(T) → H(T)
```

The supplied callback has type `F`: after choosing `T` and `Y`, `g` is used
at `B → T (T Y)`, while its result is the required value of `H(T)`.

The outer binder is assigned

```text
a : H(id) → C
C = ∀X.X → B
```

The inner variable `f` is instantiated first at `id`, so `f I : H(id)` and
`a (f I) : C`. It is then instantiated at the constant constructor
`const B`, for which both `G(const)` and `H(const)` beta-convert to `C`.
Thus `f (a (f I)) : C`, and a second constant instantiation gives the final
`C` result. The Lean proof records the three required constructor-beta
conversions explicitly (`gIdentityConv`, `gConstantConv`, and
`hConstantConv`).

## Verification

From `formal/`:

```sh
lake build Problem5.Work.Q117RebindingOmega
```

The check passed on the branch containing this note and
`Q117RebindingOmega.lean`. No `sorry`, `native_decide`, or extra axiom is
used. The theorem is generic over the ambient kind and term contexts in its
helper derivations, and `typable` closes both contexts with result type
`aTy → constantType`.

## Scope

This certifies only the first of the three graph-positive 23-node
binder-removal terms. It does not classify the other two rows, prove a lower
bound, or establish that the term has a positive recursive typing. Those
claims remain with the enumeration and source-typing tracks.
