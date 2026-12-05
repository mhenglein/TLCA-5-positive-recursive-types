# Q074 anchor bound

## Result

For every natural number `n`, let

```text
M n = λa. (λx. xⁿ a) K
```

where `x⁰ a = a`, `xⁿ⁺¹ a = x (xⁿ a)`, and `K = λu v.u`. The checked theorem

```text
Q074Anchors.iteratorAtMostTwo (n)
```

proves `Q073Reduction.AtMostTwo (Q074Iterator.iterator n)`. It bounds every
canonical principal-graph conflict head by two concrete syntax sites:

1. `loopSite n`, the result site of the applied `λx`;
2. `kestrelSite n`, the result site of the outer `λu` in the supplied K.

This covers `n = 0`; the unused `x` binder is still a producer, but no
additional conflict head can appear.

## Checked construction

The annotation uses five finite labels:

| Label | Producer edge | Role |
| --- | --- | --- |
| `outer` | `outer → value,value` | result of `λa` |
| `loop` | `loop → kestrel,value` | result of `λx` |
| `kestrel` | `kestrel → value,value` | result of `λu` and the `x` binder |
| `value` | `value → bottom,value` | result of `λv`, applications and `a` |
| `bottom` | none | unused second K binder |

The only function-position labels are `loop` and `kestrel`; selected closure
therefore contains only these labels and `value`. The recursive iterator spine
always returns `value`, including its seed. `Q072CanonicalCut.Laws` records the
individual labels at every syntax site, and `factorSites` preserves those site
images through the canonical quotient. The `locateConflict` proof then uses
`Q072CanonicalCut.conflictAtSites`: a conflict at an actual lambda site can
only be at the `loop` or `kestrel` site. `IsLamAt` and `embedIsLam` exclude
spurious dependent-site paths through the neutral iterator spine.

The proof does not merely map all conflicts to two abstract labels. It proves
the two allowed labels have exactly the two stated producer-site anchors, so
the result bounds canonical conflict classes rather than only annotation
colors.

## Evidence

Formal file:

```text
formal/Problem5/Work/Q074Anchors.lean
```

The file depends on the checked Q074 iterator definition and typings in
`formal/Problem5/Work/Q074Iterator.lean`, and on the occurrence-preserving
`Q072CanonicalCut.conflictAtSites` API. No registry, index, state, CI, or
Q074Iterator files were edited in this worker.

Checks:

```text
cd formal
lake env lean Problem5/Work/Q074Anchors.lean
lake build Problem5.Work.Q074Anchors
lake env leanchecker Problem5.Work.Q074Anchors
```

All three checks pass with no errors and no `sorry` declarations.

## Limitations

`iteratorAtMostTwo` proves an upper bound, not that both anchors are conflicts
for every `n`. The separate Q074 iterator record supplies the positive source
typing, strict System F typing, and the lower producer-link result. Combining
those facts is the next integration step.
