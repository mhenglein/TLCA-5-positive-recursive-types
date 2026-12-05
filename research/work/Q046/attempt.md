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

`demand` is an explicit raw-term bound:
`demand(var)=0`, `demand(lam b)=demand(b)+1`, and
`demand(app f u)=demand(f)-1` using natural subtraction.
`selectedAtDemand` proves directly by selected induction that a selected
result has a typing at every `spine n` with `demand m ≤ n`.  The older
`synthesizeCofinal` package remains useful when an ordinary type is also
needed; it returns one ordinary proper System F type and a cofinal threshold.

* A selected variable starts at threshold `0`; its `spine 0` declaration is
  instantiated at any proper `spine n`.
* A selected lambda recurses under a fresh `X` binder and increments the body
  threshold by one before generalizing.
* An application obtains a cofinal head spine and consumes one layer at
  `spine (n+1)`; the argument uses any one proper type from the ordinary
  synthesis branch.
* An unselected lambda uses `spine 0` for its binder and needs no cofinal
  obligation.

`selectedNeedsSelectedContext` proves that a selected output is impossible
when every label in the raw context is unselected, including the empty
context.  The proof follows a selected application function; at a selected
lambda, its binder is forced outside the set while the selected body forces
that same binder occurrence back into the set.

`finiteCofinal` proves that finitely many cofinal predicates have one common
threshold.  `commonWitnessRung` applies this to a list whose terms and
`Inputs` environments may differ.  `selectedDeclarationCanBeReused` records
the separate fact that a selected `spine 0` declaration can be instantiated at
each proper target type; this is not a claim that a monomorphic binder changes
its declaration.  The checked `projectionAt` control types the open term
`λx.y` from context `y:U₀` at every `Uₙ₊₁`, while `projectionNotAtZero` uses
`Q020Spine.leadingLambdaBoundAt` to rule out `U₀`.

## Result and evidence

PASS.  `demand`, `selectedAtDemand`, `selectedNeedsSelectedContext`,
`projectionAt`, `projectionNotAtZero`, `synthesizeCofinal`, `selectedCofinal`, `finiteCofinal`,
`commonSelectedRung`, `commonWitnessRung`, and
`selectedDeclarationCanBeReused` compile in
`formal/Problem5/Work/Q046CofinalSpines.lean`.

Targeted check:

```sh
lake build +Problem5.Work.Q046CofinalSpines
```

The check passed on Lean `4.33.1` after reusing the public Q043 helpers.

## Limits

The explicit `demand` threshold is a sound raw-shape bound, not a claim that
it is minimal.  The theorem proves same-term
System F derivations in the supplied environments; it does not prove that the
least rung is shared, that a single variable declaration can be assigned
several monomorphic types, or that a common rung alone solves the Q045 (#47)
one-conflict translation.  The module does not add a converse from failed
colorings to Fω untypability.

## Next question

Can the Q045 (#47) single-conflict construction use `commonWitnessRung` without
requiring a selected binder declaration to be polymorphic beyond its Q043
`Inputs` type?
