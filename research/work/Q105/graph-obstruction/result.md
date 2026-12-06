# Q105 graph obstruction: checked converse

## Result

`formal/Problem5/Work/Q105GraphObstruction.lean` proves:

```lean
theorem realizableBounds {V : Type}
    (edge : V → Q105GraphFamilies.Op → V → Prop) :
    Realizable edge →
      ∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h
```

Together with `Q105GraphFamilies.realizableOfBounds`, this gives the
walk-bound iff for arbitrary vertex types, arbitrary finite kinds, and
independent edge index maps.  The finite graph cycle criterion is recorded
in [`Q105FiniteClassification.finiteRealizableIff`](../../../../formal/Problem5/Work/Q105FiniteClassification.lean).

## Proof shape

1. A `Walk` is a proposition, so `walkList` exposes it as a finite operation
   word inside an existential proposition. `normalList` executes that word in
   beta-normal form.
2. Starting with `x : fam.family i (.var 0)` and `a : D`, `pathTyped` composes
   each independently typed edge. It lifts an edge operation into the fixed
   term context, instantiates its generic index, applies it, and uses full
   Curry subject reduction. Pushes produce leading lambdas; peels either add
   an argument or cancel a leading lambda.
3. `normalListMeasure` proves the resulting term is `canonical v u`, with
   `v - u` equal to the walk weight. `canonicalShape` turns this syntax into
   `Q104RigidReserve.SeedShape`, and `Q104SeedSubterms.bound` applies the
   public `Spine false` call-bound through every lambda, application, and
   constructor generalization.
4. `freshDichotomy` on `fam.family i (.var 0)` gives the two cases. A free-head
   spine bounds `u`, hence bounds `-weight` for every walk leaving `i`.
   A protected-head spine is instantiated at the terminal index and
   `lambdaBound` bounds `v`, hence bounds the weight of every walk entering
   `i`.

## Reproduction

From `formal/`:

```sh
lake build Problem5.Work.Q105GraphObstruction
lake env leanchecker Problem5.Work.Q105GraphObstruction
```

The module imports `Q104SeedSubterms`, whose checked commit is
`7ca814d`.  No axioms are added by this module.
