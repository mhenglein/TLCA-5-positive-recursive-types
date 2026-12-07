# Three callbacks that capture the outer parameter

The three closed candidates have the form λa.(λf.f (λr.f I)) C, with I = λx.x. All three have the Curry Fω type O → (O → O), where O = ∀X.X. They are rows 151, 266 and 267 of the mixed-edit census and have sizes 17, 19 and 19. [Lean proof](../../../formal/Problem5/Work/Q119Captured.lean) · [Raw-term check](check_iteration.py)

| Row | C |
|---|---|
| 151 | λg.g (λz.g a) |
| 266 | λg.g (λz.g (g a)) |
| 267 | λg.g (λz.g (a g)) |

Let G(T) = ∀X.X → T X for a unary type constructor T. Give a the type O. Each callback accepts g at G(T). In the first and third case its result has type T (O → T O). In the second case its result has type T (O → T (T O)). In the third case, a can itself be specialized to G(T) → O, so the application a g has type O.

For the inner call f I, choose T to be identity on types. Then I has type G(T) and all three result types reduce to O → O. For the outer call choose the constant constructor returning O → O. Its input G(T) becomes ∀X.X → (O → O), exactly the type of λr.f I. Its result is O → O again. Both uses are instances of one shared declaration for f.

Run `python3.12 -B research/work/Q119/check_iteration.py` and then `lake --dir formal env leanchecker Problem5.Work.Q119Captured` to reproduce the raw subjects and the proof. [Mixed-edit question](https://github.com/mhenglein/positive-recursive-types/issues/121)
