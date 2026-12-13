# Review of the local argument restriction

The [theorem](../formal/Problem5/Work/Q110Local.lean) quantifies over
any fixed leading prefix and any selected occurrence. The path relation
counts lambdas and permits either child of an application. At depth s
inside U, indices below s are new, those in [s,s+l) are local and the
rest are leading, by source scope. Equality at either endpoint matters.

The closure argument uses the exact number of enclosing lambdas and
keeps all original variable indices. It does not assume an arbitrary
target typing for an open argument survives changing its context.
Only unused declarations change. The other argument assigns bottom to
new binders while leaving the types of locals arbitrary. This explains
why a use as a value differs from a use in operator position.

A closed redex such as I I passes the demand test but fails the
dependency test. The example λz.z f passes dependency but fails demand.
Neither is a projection. These controls distinguish the two conditions
and go beyond C165's projection test. Passing both does not imply
separation. The separate [counts and replay](../research/work/Q110/local/attempt.md)
give no new global bound.
