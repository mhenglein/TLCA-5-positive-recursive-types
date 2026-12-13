# Calls to a leading variable

13 December 2026, Q110 outer-variable session. Base
`2fa9e91cd96807e688d66736a119a5fab003d801`. [Claim](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7673537847).

## Proof outline

Take a closed separator with k leading lambdas. In the body choose a
subterm x U where x denotes one of those k parameters. There can be
arbitrarily many other lambdas above the chosen site. Suppose U admits
a target typing in every well-kinded context long enough for the site
that assigns bottom to those k parameters. Every variable in scope
meets this test, even if bound by a local lambda.

Replace just the chosen application by a new variable. Bind it outside
the existing leading lambdas. This saves the size of U, less one for
the new binder, plus the deleted application. On the positive side,
give the variable the type of the application and weaken every other
branch. On the target side, open the leading binders of the shorter
term and replace free declarations by bottom. Rebuild the original
application at any required proper type by instantiating x. Check
generalization and arbitrary inner binders explicitly. Finally discard
the unused outer variable and restore the original k binders. Thus any
such separator would give a strictly shorter closed one.

Test a locally bound argument under an additional lambda, a mistaken
choice of a local operator, and the absence of leading parameters. The
claim concerns closed minimality. A typing in just one context for U
is insufficient for the general replacement rule.

## Argument

Use binder distances. At local depth l, the k leading variables have
indices l through l+k-1. The fresh outermost variable has index l+k.
Each intervening lambda raises all those indices by one. At the root of
the replacement, the old application costs 2 + nodes U and the new variable
costs one. Closing the extra parameter costs one, so the net saving is
nodes U, always positive.

On the source side, discard any unused external context, then invert the k
leading lambdas through any folds and unfolds. Append the chosen result
type to the end of the source context. This preserves all earlier indices.
The result type is valid by Q001Basis.resultValid. Rebuild the other
branches by weakening. Q001Basis.closePositive binds the leading variables
and the new one. This gives a closed positive typing of the shorter term.

On the target side, open the k+1 binders. Q039LinearExpansion.bottomAt
gives a typing with all free variables declared at O = ∀X.X. Look through
each intervening lambda without changing its actual domain. Generalization
shifts the stored types and leaves O unchanged. When a derivation needs
the replacement variable at a proper type B, use a local typing U : A
and instantiate xᵢ at A → B. This restores the original site at the
required result. Then restrict the term environment to k declarations
and close those k binders. This argument assumes no finite kind bound.

The sufficient hypothesis on U is Available k l U. It holds for any
in-scope variable by lookup. It extends under another lambda by giving
the new variable type O. A known closed target typing gives it by
weakening. For the executable pruning rule, a positive test yields a
Replace witness. The theorem least rules out that test at every smallest
closed separator.

## Planning counts

Run `python3.12 -B research/work/Q110/outer/count.py`. The script checks
sizes 1 through 11 against a second enumeration using binder levels.
It then counts larger sizes by a recurrence. For a fixed prefix of k
lambdas and l additional binders, multiply the two surviving child
counts for each application split of size n. Subtract k(k+l+n-3)
for n ≥ 3. These are exactly the choices for a leading operator and a
projection of size n-2. Neither child contains another application.
The outer sum takes the maximal initial lambda prefix exactly once.

| Size | Closed inputs | Excluded from minimality | Remaining |
|---:|---:|---:|---:|
| 15 | 12,190,623 | 6,530,562 | 5,660,061 |
| 16 | 58,083,923 | 31,934,225 | 26,149,698 |
| 17 | 283,346,273 | 159,732,738 | 123,613,535 |

These are computational counts. The [Lean theorem](../../../../formal/Problem5/Work/Q110OuterCall.lean)
proves the rule for arbitrary sizes independently of them. Some removed
terms also fail positive typing or pass an existing target test. The
counts do not measure extra savings after those checks.

## Verification and limits

Run from `formal/` with Lean 4.33.1.

```sh
LEAN_NUM_THREADS=1 lake build Problem5.Work.Q110OuterCall
lake env leanchecker Problem5.Work.Q110OuterCall
```

This rule cannot be applied merely because U has a typing in some
environment. The intervening local types may already be fixed.
Can the all-context test be enlarged to cover more arguments without
losing exact target reconstruction?
