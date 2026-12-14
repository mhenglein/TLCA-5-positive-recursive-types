# What can a least separator discard?

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7684384720).
Base 489b9bc. In a smallest separator, consider (λx.B) U in which x
does not occur in B. Assume U is available under arbitrary local types
with the leading variables at bottom. On the contracted term choose
bottom for the leading variables. Lift the exact target result at
the site using availability, even if the path enters lambdas.
Positive typing follows by reduction. Thus this site cannot be present.

As in C170, close the operand using all enclosing binders. It is
strictly smaller. If no local variable occurs, minimality and
independence make it available. If no local variable is applied and
there is no redex, use normal typing. Both conditions are necessary.

Test C177's six-node boundary. Five body nodes allow three leaves and
no lambdas, or two leaves and two lambdas. Use positivity, the alias
cut, the new erasure condition and C165 to classify all duplicators
at that boundary. Test variable binding under every placement of the
lambdas. These statements alone would not give a new numerical bound.

Proposed result for review. If a least separator is λa₁…aₖ.F U
with |F| = 6, then k ≥ 1 and F = λx.x (x aᵢ) for some prefix
variable aᵢ. In particular |F| ≥ 7 for a closed application.
In the equality case neither I nor K can be U, by C178. This
does not assert that the pattern is ever a least separator.

The only five-node split with two two-node lambda children
has the form (λy.v) (λz.w). If v = y the call is linear.
Otherwise the operand has no local application and no redex,
so the new erasure test excludes it. In each other application
split each child must use x exactly once by C177. A three-node
child is either λy z.x or x aᵢ by the outer-call test and C171.
C171 excludes every ordering except x (x aᵢ).
