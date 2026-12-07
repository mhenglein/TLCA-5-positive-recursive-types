# Iterating three callbacks in Curry Fω

The same shared function can accept its own output arbitrarily many times in three families. This gives Fω typings for 34 shorter terms found by mixing application and binder deletions in the 24-node witness. Four have 16 nodes. The Lean table keeps each original term, including the application that binds the shared function. [Proof and exact subjects](../../../formal/Problem5/Work/Q119Iteration.lean)

Write O for ∀X.X. Define P₀(X) = X and Pₙ₊₁(X) = O → Pₙ(X). A value at level n has type ∀X.X → Pₙ(X). Identity has level zero.

The shared callback quantifies a unary type constructor T. Its argument has type ∀X.X → T X. Choose T = Pₙ independently at each call. The unused parameter z can always have type O.

| Callback | Result at argument y of type Y | Output level |
|---|---|---|
| λg y.g (λz.g y) | T (O → T Y) | 2n + 1 |
| λg y z.g (g y) | O → T (T Y) | 2n + 1 |
| λg y.g (λz.g (g y)) | T (O → T (T Y)) | 3n + 1 |

All three outputs have the input form for the next call. The theorem `iterateTyping` checks the resulting type for every finite number of calls. The seed can be identity or a parameter supplied either before or after the shared function. The finite table also allows applications to surrounding variables with explicit types. [Checked constructions](../../../formal/Problem5/Work/Q119Iteration.lean)

Run `python3.12 -B research/work/Q119/check_iteration.py` from the repository root. It reads the original 24-node term from Lean, rebuilds its mixed-edit graph using named binding sites, and proves by definitional equality that all 34 selected table entries are the actual raw candidates. For independent kernel replay run `lake --dir formal env leanchecker Problem5.Work.Q119Iteration` after the build. [Independent check](check_iteration.py) · [Mixed-edit question](https://github.com/mhenglein/positive-recursive-types/issues/121)
