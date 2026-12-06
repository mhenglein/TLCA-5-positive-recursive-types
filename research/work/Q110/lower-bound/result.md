# Q110 lower-bound checkpoint

This checkpoint proves a universal lower bound of five syntax nodes for every
closed separator. The node measure is the repository's `Q039LinearExpansion.nodes`.

```lean
theorem separatorNodesAtLeastFive {m : Term}
    {a : Positive.Ty} (positive : Positive.HasType [] m a)
    (untypable : ¬ Omega.Typable m) :
    5 ≤ nodes m
```

The proof has four pieces. Every term has at least one node. Every closed term
has at least two nodes. Every beta-redex has at least four nodes, and a beta
redex in a closed subject has at least five nodes because its argument is
closed at the redex root. `Q039LinearExpansion.separatorHasRedex` supplies a
redex for every separator because every beta-normal term has an Fω typing.

This is a proved floor, not a proof that 28 is minimal. It leaves the interval
from 5 through 27 open. The next lower-bound step should classify small closed
redexes and prove that their target typings survive linear and erasing
expansion.

The direct module builds against Lean 4.33.1. It does not alter shared imports,
the registry or the axiom ledger until an integrator reviews the result.
