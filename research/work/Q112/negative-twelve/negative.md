# Negative residuals at twelve nodes

This workstream formalizes the 101 exact-size-12 residuals whose signed
constraint graphs are classified as `negative_cycle` by
`research/work/Q110/finite-typing/residual_graphs.py 12 --show-terms`.

The public Lean interface is
`formal/Problem5/Work/Q112NegativeTwelve.lean`:

- `negativeCases : List Term` contains exactly the 101 negative residuals in
  the export order.
- `excluded {m} : m ∈ negativeCases → ¬ Positive.Typable m` excludes every
  listed term for arbitrary valid positive-typing contexts.
- `noOddCycleTwoOutput` handles a two-edge output/input cycle.
- `noOddCycleThree` handles the three-edge input/output/output cycles.

The generated cases use `Q038SourceSemantics.sourceEquations`. After exposing
the recursive equations and simplifying de Bruijn lookups, `arrowInj` reduces
the source equations to the corresponding graph edges. The cycle lemmas then
apply the kernel-checked `noOddCycle` semantic obstruction. The 101 walks have
lengths 1 (2 cases), 2 (80 cases), or 3 (19 cases); the length-1 cases use
`noInputLoop`, and two-edge input/output cases reuse
`Q110NegativeEleven.noOddCycleTwo`.

This file proves only the 101 negative residuals. It does not certify the
residual export, classify the other 261 size-12 residuals, or prove the global
size-12 lower bound without the parent coverage and ordinary-typing results.

From `formal/`:

```sh
lake build Problem5.Work.Q112NegativeTwelve
lake env leanchecker Problem5.Work.Q112NegativeTwelve
```
