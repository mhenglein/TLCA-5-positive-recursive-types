# Immediate redex heads in the principal quotient

For any occurrence of (λx.m) u, the class of this λx contains just its literal result site. No arrow in the principal graph has that class as either child. A conflict link starts at an input and follows only outputs, so no link can end at this lambda. These conclusions hold in open terms, under arbitrary binders, and without a source positivity assumption. [Lean proof](../../../formal/Problem5/Work/Q075RedexSites.lean)

Mark the result of a lambda exactly when it is the direct function child of an application. Variable occurrences and their binders are unmarked. Both children of every raw arrow are unmarked. Induction on the quotient equality proves that two identified sites are either the same site or both unmarked. This supplies the general literal-site argument left open by the [two-instance isolation model](../Q069/quotient-isolation.md).

Suppose two distinct classes link to each other and there are at most two conflicting heads in total. If u at any immediate redex were selected, that redex's λx would be a third conflicting head. Thus **every immediate redex operand in such a term must be unselected**. The closedness and positivity hypotheses of #77 can be added freely. Lambdas exposed after an application and comparisons below unselected values still need separate arguments. [Issue #77](https://github.com/mhenglein/positive-recursive-types/issues/77)

From `formal/` run `lake build Problem5.Work.Q075RedexSites` and `lake env leanchecker Problem5.Work.Q075RedexSites`.
