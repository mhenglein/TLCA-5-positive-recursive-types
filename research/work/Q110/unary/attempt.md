# A unary callback rule

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7679127013).
Start at 904ad2b.

Try the higher kind from Q117 without fixing the syntax of the callback.
Bind g at ∀X. X → T X for a fresh unary constructor T. A callback body
may use variables, lambdas and applications headed by that binder.
Generalize T once. Each call of the shared function then chooses T from
the actual argument of type ∀X. X → A. If the callback body starts with
a lambda, make the result polymorphic in that same form so calls can nest.
Track which local variables admit this form, including under intervening
lambdas. An arbitrary variable of rigid type X does not qualify.

Prove soundness on raw terms, check the 56 search misses as a separate list,
and try to falsify any rule that confuses binders. Check the exact subject
syntax, kernel replay, hypotheses and axiom sets. A success here need not give
a strict System F typing or a larger numerical lower bound.
