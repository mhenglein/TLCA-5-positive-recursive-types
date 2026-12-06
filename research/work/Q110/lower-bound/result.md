# Q110 lower-bound checkpoint

This checkpoint proves a universal lower bound of six syntax nodes for every
closed separator. The node measure is the repository's `Q039LinearExpansion.nodes`.

```lean
theorem separatorNodesAtLeastFive {m : Term}
    {a : Positive.Ty} (positive : Positive.HasType [] m a)
    (untypable : ¬ Omega.Typable m) :
    5 ≤ nodes m
```

The public Q110 form is the following. It keeps the problem's definition of
closedness separate from positive typability: `InScope 0` proves that the raw
term has no free variables, while `Positive.Typable` may use any valid context.

```lean
theorem closedSeparatorNodesAtLeastFive {m : Term}
    (scope : InScope 0 m) (positive : Positive.Typable m)
    (untypable : ¬ Omega.Typable m) :
    5 ≤ nodes m
```

The stronger theorem is:

```lean
theorem closedSeparatorNodesAtLeastSix {m : Term}
    (scope : InScope 0 m) (positive : Positive.Typable m)
    (untypable : ¬ Omega.Typable m) :
    6 ≤ nodes m
```

The five-node floor has four small pieces. Every term has at least one node.
Every closed term has at least two nodes. Every beta-redex has at least four
nodes, and a beta redex in a closed subject has at least five nodes because its
argument is closed at the redex root. `Q039LinearExpansion.separatorHasRedex`
supplies a redex for every separator because every beta-normal term has an Fω
typing. The six-node strengthening first restricts an arbitrary positive
typing of an `InScope 0` term to the empty context, then applies C126.

This is a proved floor, not a proof that 28 is minimal. If the upper track's
25-node candidate verifies, the numeric interval from 6 through 24 remains
open. The next numeric step should classify small closed redexes and prove
that their target typings survive linear and erasing expansion.

The same module also replays C126's structural obstruction:

```lean
theorem closedSeparatorHasThreeConflictHeads {M : Term} {ty : Positive.Ty}
    (positive : Positive.HasType [] M ty)
    (untypable : ¬ Omega.Typable M) :
    ∃ a b c, Conflicts M a ∧ Conflicts M b ∧ Conflicts M c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c
```

The Q110-quantified wrapper is also checked:

```lean
theorem closedSeparatorHasThreeConflictHeadsQ110 {M : Term}
    (scope : InScope 0 M) (positive : Positive.Typable M)
    (untypable : ¬ Omega.Typable M) :
    ∃ a b c, Conflicts M a ∧ Conflicts M b ∧ Conflicts M c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c
```

The new lower-bound bridge is kernel checked. `LambdaSite` is first related to
the structural `IsLamAt` predicate. An induction on the term then proves that
three distinct lambda sites imply at least three literal lambda nodes. A
separate beta induction proves `lambdaCount m + 3 ≤ nodes m` for every beta
step. Combining these with `separatorHasRedex` gives the six-node floor.

The reusable public entry point is
`threeConflictHeadsGiveLambdaNodes`: it accepts the C126 existential of three
distinct `Conflicts` vertices and returns `3 ≤ lambdaCount M`. The exact Q110
wrapper is `closedSeparatorHasThreeLambdaNodes`.

The bridge counts lambda nodes, not conflict heads as a quotient cardinality;
it does not claim that each head is a separate raw graph vertex beyond the
three distinct heads supplied by C126.

The direct module builds against Lean 4.33.1. It does not alter shared imports,
the registry or the axiom ledger until an integrator reviews the result.

Integrator status: the master track has since checked a stronger ten-node
global floor (`36e019f`) and a 24-node witness (`cba3dd1`). This scoped branch
contributes the independently replayable C126-to-lambda bridge and the
six-node fallback; it does not replace that stronger master result.
