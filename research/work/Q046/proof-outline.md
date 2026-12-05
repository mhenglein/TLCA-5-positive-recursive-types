# End-to-end proof outline

Date / author / session: 2026-12-05 / Codex correspondence
Approach and related IDs: Q043 arbitrary consumer sets; Q046 cofinal spines
Base commit: `d5c21efad159e0b1bb703132c6c74b0acdddc549`
Status: reviewed proof

## Exact input and conclusion

Input is `Colored S g m a` with `Inputs S d g e`.  The explicit bound is
`demand(var)=0`, `demand(lam b)=demand(b)+1`, and
`demand(app f u)=demand(f)-1`.  The formal conclusion is

```lean
∃ t, Proper d t ∧ SystemF d e m t ∧
  (S a → ∃ N, ∀ n, N ≤ n → SystemF d e m (spine n))
```

For a finite list of selected witnesses, `commonWitnessRung` gives one `N`
with the same rung in each witness's own `SystemF` environment.

## Construction contracts

`spine n` is `∀X.X` at zero and adds one `X →` layer at each successor.  The
Q043 `pureSpine`, `extendInputs`, `liftInputs`, and `consume` lemmas are used
unchanged.  `consume` maps a head at `spine (n+1)` and an argument of any
proper type to an application at `spine n`; at zero it instantiates `∀X.X`
with an arrow ending in `U₀`.

## Route

1. For a variable, `Inputs` gives `spine 0` when its label is selected.
   Instantiate that declaration at each proper `spine n`.
2. For a selected lambda, use the Q043 lambda rule to give the binder a fresh
   type variable.  The selected body is cofinal by induction.  Generalizing a
   body derivation at rung `k` yields the lambda at rung `k+1`.
3. For an application, the function label is selected.  Use its cofinal
   head at `n+1`, synthesize the argument once at a proper type, and apply
   `consume`.  A base type for the whole application is obtained from one
   head rung.
4. For an unselected lambda, retain ordinary synthesis with a `spine 0`
   binder and discharge the cofinal implication vacuously.
5. Induct over a finite list of cofinal predicates, taking the maximum of the
   head and tail thresholds.  Package terms with separate environments in
   `SelectedWitness` for the common-rung corollary.
6. Independently induct on `Colored` with an all-unselected context.  A
   selected application follows its selected function; a selected lambda
   creates the binder contradiction.  The empty context is a special case.
7. The open projection `λx.y` in context `y:U₀` is typed at every successor
   rung, but `Q020Spine.leadingLambdaBoundAt` rules out `U₀`.

Every step preserves the literal term.  The only imported semantic premise is
the Q043 `Colored`/`Inputs` judgment; no positivity or graph finiteness is
used here.

## Stronger claims to avoid

Do not call the `demand` threshold minimal.  Do not infer Fω untypability from the
absence of an admissible coloring.  Do not infer that several monomorphic
term-variable declarations can be assigned different types in one derivation.

## Discriminating falsification

The selected-variable control checks independent instantiation of one `U₀`
declaration at arbitrary proper targets.  The selected-lambda branch checks
that repeated binder use remains at one fresh type-variable declaration.  A
future Q045 (#47) counterexample must therefore involve the interaction between
several contexts or a required type outside the cofinal spine family.

## Review and formalization

The named Lean module compiles with the pinned toolchain using
`lake build +Problem5.Work.Q046CofinalSpines`.  The next review should map
`commonWitnessRung` into the Q045 (#47) one-conflict context and check that its
environment is still an `Inputs` witness after all captures are shifted.
