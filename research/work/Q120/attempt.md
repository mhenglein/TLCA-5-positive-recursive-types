# Classifying the 18-node minimizers

[Scope and validation plan](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/124#issuecomment-7692443859)
at 5e630d3cceac914ec893e0c6ef82e2e88e24dc7f on 14 December 2026.
The [route](../../questions/Q120.md) separates the direct cases from
coverage. Use the unchanged [size-17 lower bound](../../claims/C180.md).
No new search at smaller sizes is needed to prove that any size-18
separator is least.

## The 25 direct cases

[Result](../../claims/C184.md) · [Review](../../../reviews/q120-direct.md)

The same pinned Lean 4.33.1 toolchain checks all 25 without the
generated lower-bound tables. From the repository root run

```sh
(
  cd formal || exit 1
  export LEAN_NUM_THREADS=1
  lake build Problem5.Work.Q120Residual || exit 1
  for name in Pair Strict Schemes Residual; do
    lake env leanchecker "Problem5.Work.Q120$name" || exit 1
  done
  lake env lean --stdin <<'LEAN'
import Problem5.Work.Q120Residual
open Problem5.Work
#check Q120Pair.pair
#check Q120Residual.answer
#print axioms Q120Pair.positive
#print axioms Q120Pair.noOmega
#print axioms Q120Pair.pair
#print axioms Q120Strict.strict
#print axioms Q120Schemes.typable
#print axioms Q120Residual.exactLists
#print axioms Q120Residual.counts
#print axioms Q120Residual.classify
#print axioms Q120Residual.answer
LEAN
)
```

All four modules compiled and passed kernel replay. The new positive
derivation uses propext. The unrestricted exclusion, strict typing,
scheme typing and classification by target or identity with a witness
use propext and Quot.sound. The pair theorem and equivalence for the
list additionally use Classical.choice. Neither the partition equality
nor the counts and distinctness theorem uses any axiom. The initial
build corrected an open-namespace directive and an identifier reserved
by Lean. No mathematical case was dropped.
