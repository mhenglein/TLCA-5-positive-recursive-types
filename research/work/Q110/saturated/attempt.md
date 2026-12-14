# Removing a shared projection when its binder is always applied

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7683054403).
Base e99a55b. Let I = λv.v and K = λv z.v. Consider any term
containing (λx.B) P where P is I or K. Require every occurrence of
the indicated x to be the immediate function in x U. Extra arguments
and nested calls are allowed.

Use the marker erasure test of Q036 to detect this condition under
binders. Contract the redex, then contract just the inserted projection
calls. Each x U leaves the shortened U for I, or λz.U with a fresh z
for K. Check that the size drops, positive typing is preserved by beta
reduction and the shortened target typing lifts at its exact result
type. Lift through arbitrary surrounding syntax, including binders.
Test nested, shadowing and bare occurrences. This would exclude these
redexes in every least closed separator. It does not assume a bound on
conflicting heads. C091 rules out lifting arbitrary types if there are
also bare occurrences. C093 has different graph hypotheses.
