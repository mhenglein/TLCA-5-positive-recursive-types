# The first redex in a least closed separator

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7673817136)
at 3f64fb8457c4128a87b11eb6f0dc9af0df6f3ebe, 13 December 2026.

## Route

Open k leading lambdas and consider an application reachable through either
child of applications only. No further local declaration intervenes. Its
argument closes with the same k lambdas. It has a source typing and is
strictly smaller, so a least closed separator gives it a target typing.
Put all free declarations at bottom and allow arbitrary extra kind binders.

If the function is a variable, use C165 to replace this application.
If it is an erasing lambda, contract it, then restore the application in
a target typing of the shorter term. If it uses its parameter once or
the argument is a variable, apply exact expansion or alias expansion.
Preserve scope in all contractions. This would leave only duplicating
lambda heads with nonvariable arguments. Descend along the left child
to find such a head whenever the body is an application.

Test both branches of the application context, arbitrary prefixes, a
nonlinear alias and an erasure depending on a leading binder. Do not
descend under a local lambda. Its declaration need not be bottom.

## Proof

Write the closed subject as λᵏ.C[F U], where C uses only applications
around its hole. Both branches of an application use the same environment.
Invert the leading lambdas and the applications through source folds and
unfolds. This gives U the source environment of length k. Bind it again.
The new λᵏ.U is strictly smaller because at least F and the application
are gone. Minimality among **closed** terms now gives λᵏ.U a target typing.

Opening this target typing gives a typing of U. Give every free variable
the type bottom = ∀X.X, then restrict to exactly k declarations. Close the
kind context and lift the typing to any kind context by type substitution.
This last step matters when the target typing of C generalizes at the site.
The argument may use any leading parameter. A local binder inside C would
invalidate the argument, which is why Frame has no lambda constructor.

If F is a variable, [C165](../../../claims/C165.md) now applies. If F is a
lambda, contract the application. Positive subject reduction retains the
actual environment, so rebinding the same prefix gives a closed source
typing. Consider a target typing of this shorter contractum. Open its
leading lambdas and declare those variables at bottom as before. Expand
at the required result type under each application and type rule, including
generalization. The expansion uses one of three facts.

* With zero uses of the binder the argument typing just proved suffices.
* With one use, exact linear expansion reconstructs the original typing.
* With a variable argument, alias expansion works for any number of uses.

In each case the contraction strictly shortens the term. The third saves
three nodes even when the parameter occurs many times. Reclosing the
restored typing contradicts separation. Therefore a redex visited this way
must duplicate a nonvariable. Recursing into both children proves required.
A variable alone under k binders takes a bottom typing. A maximal prefix
thus leaves an application, and following left children reaches a redex
with the stated properties.

## Size estimates

Run `python3.12 -B research/work/Q110/head/combined.py`. The recurrence
counts syntax only. It makes no claim of positive typability or separation.
The direct control generates named terms at sizes 1 through 12, including
all choices of variables, and applies the two predicates literally.

Inside a lambda count uses of one distinguished local variable with
multiplicities 0, 1 and at least 2. Add multiplicities at an application,
capping at 2. Subtract forbidden calls on projections from C165. Their
only argument leaf either uses the distinguished variable once or selects
a different variable. The head cannot be the distinguished local.

At the surface a function can be another passing application, or a lambda
using its parameter at least twice. In the latter case the argument must
be a lambda or a passing application. A further variable argument is
allowed in the former case. Sum over the unique maximal prefix and omit
bare projections. The counts are independent of the Lean proof.

| Nodes | Closed | After C165 | After both |
| ---: | ---: | ---: | ---: |
| 15 | 12,190,623 | 5,660,061 | 286,051 |
| 16 | 58,083,923 | 26,149,698 | 1,372,734 |
| 17 | 283,346,273 | 123,613,535 | 6,699,970 |
| 18 | 1,413,449,148 | 597,219,130 | 33,233,910 |

A future search can enumerate this restricted grammar directly. It would
still need a coverage proof and certificates for every surviving case.
Neither rule replaces the exact four-way size-15 coverage requested in Q118.
