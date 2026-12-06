# Q090 tree composition

The local two-rail interface is checked through the constructor and conversion
lemmas in `Q090TreeComposition.lean`. It expresses one step as

```text
C x (H y)  ->  C (H x) y
```

and proves its kinding for every binary constructor and unary step. The
literal repeated-step lemmas are also checked. The remaining application case
needs a conversion between the instantiated `resultTy` of the higher-kinded
operator and the recursively named `treeBidirTy`. The obstruction is only
constructor substitution under two nested universal binders. The attempted
proof exposed the exact residual conversions in Lean and did not use `sorry`.

The complete original observer for every unreduced numeral tree is checked by
`Q102PureIteratorFamily.treeObserver`, which uses one declaration for the
bound tree and specializes its family at the two calls. The public wrapper
`Q090TreeComposition.observer` imports this theorem and gives

```text
Omega.Typable (Q089Rechoose.use t.term)
```

for every `NumeralTree t`. This is sufficient for existence in #92 and covers
the three-leaf value-512 control. The stronger declaration indexed by the
exact push and peel stack lengths remains a separate formalization target.

Checks from `formal/`:

```sh
lake build Problem5.Work.Q090TreeComposition
lake env leanchecker Problem5.Work.Q090TreeComposition
```

