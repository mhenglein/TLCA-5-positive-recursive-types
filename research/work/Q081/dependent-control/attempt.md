# Q081 dependent-argument control

## Checked result

The proposed dependent supplier is

```text
W = λh. h ((λz.z) (h I))
I = λv.v
M = λa. (λx. x a) W
```

The exact closed Lean terms are `nonnormalSupplier` and `subject` in
`formal/Problem5/Work/Q081DependentControl.lean`.  The inner argument calls
the selected head `h` before the internal beta-redex, so this is outside the
independent-argument theorem from Q081.

The module proves both judgments directly:

```lean
theorem sourceTyping : Positive.HasType [] subject supplierTy
theorem strictTyping : SystemF [] [] subject fSupplier
```

The source derivation gives `h` the positive endofunction type on the identity
type.  The strict derivation gives the same shape a System F type: `I` has the
closed polymorphic identity type `P`, `h` has `P → P`, `W` has `(P → P) → P`,
and the outer `a` has type `P → P`.

## Principal-graph check

The repository's Q071 graph implementation was run with Python 3.12:

```text
python3.12 research/work/Q081/dependent-control/graph_check.py
```

It reports:

```json
{
  "source": "simple",
  "full_classes": 7,
  "full_conflicts": [0, 1, 3, 5],
  "full_producer_links": [[1, 0, 0], [1, 5, 1], [3, 5, 0]],
  "relational_conflicts": [3, 4, 10],
  "relational_producer_links": [[3, 4, 0]],
  "supplier_full_class": 0,
  "supplier_selected": true
}
```

Thus the proposed term is source-positive in the weaker `simple` class and
the supplied W occurrence is selected, but it is not a positive-recursive
two-head control: its literal graph has four conflict origins, so it fails
`AtMostTwo`.  The graph therefore rules out this exact nonvacuity candidate
for the #83 linked two-head premises.  This is a graph obstruction, not a
typing obstruction: both source and strict System F derivations compile.

I also tested the direct client variant `λa.(λx.a x) W`; its full graph has
two conflicts but the W operand is unselected, so it does not repair the
missing selected-supplier premise.

## Compact dependent competitors

The same graph script also records two smaller dependent suppliers:

```text
W₁ = λh p. h ((λz.h p) p)
W₂ = λp h. h ((λz.h p) p)
```

For `λa.(λx.x a) Wᵢ`, both source classifications are `simple`, and the W
operand is selected.  In the producer-only relational census they have,
respectively, two conflict origins and one link:

```text
W₁: conflicts [3,4], links [(3,4,0)]
W₂: conflicts [2,3], links [(3,2,1)]
```

The full literal quotient returned by the same Q071 implementation reports
four conflict origins `[0,1,3,5]` for each.  The separate Lean graph/selection
certificate for `W₁` is being handled by the coordinator; this branch does not
duplicate that proof.  The complete machine-readable output is produced by
`graph_check.py`.

## Boundary

This control does not establish the general dependent-argument theorem.  It
shows that the first natural dependent argument is directly typable, while
the same small client fails the two-head graph bound even though W is
selected.  A useful next search must alter the surrounding client or prove
that selected head-dependent arguments force more than two conflict origins.
