# Repeated head at two application depths

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7677725642).
Base 4a11790. First compare with both C167 tables. Then prove the rule
for every positive typing on the unchanged raw term.

Follow the function in each application and the body of each lambda.
Track the free head variable, the number of outputs to follow from its
type and the number of outputs to follow from the current result. At a
call on the same head, test whether the input leads back to the function
through outputs alone. Prove exclusion with a single input edge, using
the actual positive arrow equations. Check local binders, a path crossing
a beta redex, and the first invalid extension of the comparison.

No graph counts establish a new lower bound. Replay with Lean 4.33.1,
check axioms and obtain independent review.

## Result

Consider the call `x a x`. If x has type A → B → C then its second
argument forces B = A → B → C. This is a cycle with one input edge.
In `x (x a)`, x may have type A → A and a may have type A.
The difference between the two examples persists at every depth.

At a given site, the [Lean function](../../../../formal/Problem5/Work/Q110Spine.lean)
`head` follows function children and lambda bodies. At the leaf start
with a variable and counts (0,0). On returning through a lambda, discard
a head bound there. Otherwise adjust its index and increase the second
count. On returning through an application, decrease the second count
if possible. If it is zero, increase the first. The two counts are
the unmatched applications and unmatched lambdas. This does not
perform beta reduction or substitute an argument for a bound head.

Suppose the function and argument refer to the same variable, with
counts (p,0) and (r,q). Each path identifies a common endpoint between
the variable's semantic type, after following the first count of
outputs, and the subterm's type, after following the second count.
This follows by induction using injectivity of arrow outputs. If r ≤ p,
follow the function's input, then q outputs, then p-r more outputs.
This returns to the function. The first step is the only input. The
positive semantics [exclude this cycle](../../../claims/C045.md).
Consequently p < r. The test recurses under every binder.

Conversely take r=p+1+k. Let O be atomic and write C(n,T) for n
arrows with domain O ending in T. Put D=C(q,O), E=C(k,O).
Give x type C(p,D→E), a type O and y type D. Apply x to p copies
of a. Supply as its next argument q lambdas around the result of
applying x to p copies of a, then y, then k more copies of a.
That body has type O. Its q lambdas give it type D. Close the three
variables to obtain a simply typed example with the prescribed counts.
The Lean conclusion `realizable` is an equivalence for existence of
a positive typing with these counts. No general typing decision follows.
In particular, a deeper argument may itself contain a forbidden call.

## Evidence and limits

Use a fresh checkout with Python 3.12 and Lean 4.33.1. The input is the
[C167 export](../sixteen/attempt.md) produced with `--show-terms`.

```sh
export LEAN_NUM_THREADS=1
(cd formal && lake build Problem5.Work.Q110Spine && lake env leanchecker Problem5.Work.Q110Spine)
python3.12 -B research/work/Q110/spine/compare.py "$size16"
```

A clean 37-job build and kernel replay passed. The three main theorems
use propext, Classical.choice and Quot.sound. The controls use only
propext. They check shadowing and a call whose argument contains a
redex, among other cases.

The [comparison](compare.py) verifies the two ordered subject hashes.
It traverses each spine from the root, tracks absolute binder levels
and counts pending arguments. The [Lean scan](scan.lean) works from
the leaf with relative indices. All 28,430 answers agreed.

Count a term once in the highest row that applies anywhere in it.

| Exclusion by priority | Negative | Graph-positive |
|---|---:|---:|
| Same variable under zero or more lambdas, no cancellation | 20,794 | 0 |
| Argument head already applied, no cancellation | 264 | 0 |
| Matching an application with a lambda required | 826 | 0 |
| No such conflict | 5,111 | 1,435 |

The counts are computational. They concern the two residual tables after
the earlier tests, including plain self-application, have already run.
The check removes 21,884 of 26,995 negative obligations. It cannot
exclude any actual positive term. The unrestricted size bounds require
separate coverage proofs. A next test could connect different variables
when the input of one leads to the output of another.
