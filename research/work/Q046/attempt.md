# Attempt

Date / author / session: 2026-12-05 / Codex correspondence
Approach ID (`Axxx`): Q043 set-indexed synthesis
Base commit: `d5c21efad159e0b1bb703132c6c74b0acdddc549`
Status: completed, pending integration

## Exact question

Given `h : Colored S g m a` and `ctx : Inputs S d g e`, does `S a` imply
that the same term `m` has every `spine n` type above a finite threshold?
Can finitely many such terms share one rung while retaining their own
compatible environments?

## Assumptions and definitions

`spine 0` is `∀X.X`; `spine (n+1)` is `∀X.X → spine n`.  `Proper` and
`SystemF` are the Q043 proper-type Curry System F judgment.  `Inputs` supplies
proper declaration types and forces every selected declaration to have
`spine 0`.  `Colored` requires selected application-function labels and, at a
selected lambda result, an unselected binder label and selected body result.

## Method

`synthesizeCofinal` strengthens Q043 synthesis.  It returns one ordinary
proper System F type and, for a selected result, a threshold `N` with a typing
at every `spine n` for `N ≤ n`.

* A selected variable starts at threshold `0`; its `spine 0` declaration is
  instantiated at any proper `spine n`.
* A selected lambda recurses under a fresh `X` binder and increments the body
  threshold by one before generalizing.
* An application obtains a cofinal head spine and consumes one layer at
  `spine (n+1)`; the argument uses any one proper type from the ordinary
  synthesis branch.
* An unselected lambda uses `spine 0` for its binder and needs no cofinal
  obligation.

`finiteCofinal` proves that finitely many cofinal predicates have one common
threshold.  `commonWitnessRung` applies this to a list whose terms and
`Inputs` environments may differ.  `selectedDeclarationCanBeReused` records
the separate fact that a selected `spine 0` declaration can be instantiated at
each proper target type; this is not a claim that a monomorphic binder changes
its declaration.

## Result and evidence

PASS.  `synthesizeCofinal`, `selectedCofinal`, `finiteCofinal`,
`commonSelectedRung`, `commonWitnessRung`, and
`selectedDeclarationCanBeReused` compile in
`formal/Problem5/Work/Q046CofinalSpines.lean`.

Targeted check:

```sh
lake build +Problem5.Work.Q046CofinalSpines
```

The check passed on Lean `4.33.1` after reusing the public Q043 helpers.

## Limits

The threshold is constructive but not minimal.  The theorem proves same-term
System F derivations in the supplied environments; it does not prove that the
least rung is shared, that a single variable declaration can be assigned
several monomorphic types, or that a common rung alone solves the Q047
one-conflict translation.  The module does not add a converse from failed
colorings to Fω untypability.

## Next question

Can the Q047 single-conflict construction use `commonWitnessRung` without
requiring a selected binder declaration to be polymorphic beyond its Q043
`Inputs` type?
