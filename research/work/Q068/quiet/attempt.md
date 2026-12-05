# Direct System F typing for quiet supplied lambdas

## Result

The new Lean module `formal/Problem5/Work/Q068Quiet.lean` replays the finite
tree construction behind `Q075OriginTrees.rankedIfQuiet` and turns its tree
annotation into an actual strict System F derivation.

For a closed raw term `M`, assume every syntactically supplied lambda
occurrence with a live pending function call has an unselected binder. The
theorem

```text
Q068Quiet.quietSystemF
```

then constructs a proper strict System F type for the identical, unreduced
term `M`.

The finite annotation uses two tree shapes. An arrow tree maps to an ordinary
System F arrow. A neutral tree maps to the closed polymorphic type
`∀X.X`. A neutral function can accept any finite proper argument by
instantiating this type at `A → ∀X.X`, then returning the same neutral output.
The copied pending-call induction chooses a finite arrow tree for each raw
subterm and uses the quietness hypothesis exactly when a live supplied lambda
would otherwise need a selected binder.

The proof therefore establishes a reusable sufficient condition for #69. It
also gives the requested boundary for a direct finite-tree proof. The argument
does not allow one live supplied conflicting binder. Extending it by one
exception requires a different package invariant, such as the rank-indexed
construction in `Q062OneConflict`; simply assigning that binder another tree
does not preserve the `contextOK` induction.

## Scope

This is a same-term strict System F theorem. It does not assert that every
two-conflict one-way graph is quiet, and it does not settle #69. The known
iterator family has a supplied conflicting `K`, so it lies outside this
fragment. The theorem is complementary to the graph rank result in
`Q068Height` and to the reciprocal-origin proof in `Q075OriginTrees`.

## Checks

```sh
cd formal
lake build Problem5.Work.Q068Quiet
lake env leanchecker Problem5.Work.Q068Quiet
```

Both checks pass on base `c9976809fde1fe79a1721790319f2527271ebede`.
