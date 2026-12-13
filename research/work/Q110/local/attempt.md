# Which variables must the argument use?

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7675311974).
Base 9d4e4e506f10b5fb9deff0e41f122877a9cd2ac3.

Fix a prefix of k leading lambdas. At a call x U on a prefix
variable, count the l further lambdas on the path to that call.
Seek two necessary conditions in a minimum.

1. U must use some variable from those l lambdas. Otherwise close U
   with the k+l enclosing binders, obtaining a smaller positive term.
   Minimality supplies a target typing. Reopen it with every free
   variable at bottom. Changing the l unused types cannot matter.
2. U must contain a beta redex or apply one of those l variables.
   Otherwise type U recursively. Assign bottom to any new binder
   inside U and instantiate bottom at the head of each application.
   A local variable used as a value may keep its actual type.

Either successful typing makes U available to C165, which replaces x U
by a fresh outer variable. Prove the statement for arbitrary paths.
Test the boundaries on the argument in the size-24 example, a local
leaf under a new binder, a leading variable shifted under a binder,
and a beta redex. Do not assume that passing either test suffices.

## Result and scope

Lean proves both conditions for every site. If U is beta-normal, the
second condition requires an application headed by a local. The local
need not be the nearest binder. A redex anywhere in U satisfies the
second condition, including in a subterm that will later be erased.
The first condition is still necessary in that case.

For the first proof, the number of surrounding lambdas accounts for
the entire cost of closing U. The application node and the occurrence
of x already make the closed U strictly shorter. The source derivation
restricts to that occurrence, including through fold and unfold rules.
At the target, bottom is ∀X.X. Changing types of absent variables
under type generalization uses the lifted term context.

For the second proof, a local used only as a value takes its type
from the context. A variable used as an operator must instead come
from the leading prefix or a fresh binder inside U. Both have type
bottom. At an application to a term of type A, instantiate the
operator at A → bottom. The application again has type bottom.

The [source](../../../../formal/Problem5/Work/Q110Local.lean) gives the
syntax tests, path relation and proof. In the 24-node example a (f I)
has two intervening binders, f and r. The argument applies f. By
contrast, λz.z f uses f but applies only z. A leading call on this
argument cannot occur in a smallest example.

## Checks

On 13 December 2026 a fresh Lean 4.33.1 build and kernel replay passed.
The theorem `necessary` uses propext, Classical.choice and Quot.sound.
The executable controls have no axioms.

```sh
cd formal
export LEAN_NUM_THREADS=1
lake build Problem5.Work.Q110Local
lake env leanchecker Problem5.Work.Q110Local
lake env lean --stdin <<'END'
import Problem5.Work.Q110Local
#print axioms Problem5.Work.Q110Local.necessary
#print axioms Problem5.Work.Q110Local.controls
END
```

For a separate computational comparison, use the output of the
[C167 scan](../sixteen/attempt.md) with `--show-terms`. From the root
run `python3.12 -B research/work/Q110/local/compare.py "$work/size16"`.
The script tracks binder levels from the root, independently of the
index intervals used in Lean.

Of 26,995 negative subjects, 61 failed just the second test and two
failed both. All 1,435 graph-positive subjects passed. The SHA-256
digests of the compact JSON term lines were
`5b08d88dcee0564ce0c6f44277fcb68b144c02742b2544b0dd6f275712f30841`
and `c7e43376a5efd8b52ca8e1a2cf9d1f677df533fa8186ceafb32dc2943d9e546b`
respectively. These are counts on two restricted tables. The theorem
does not rely on them or raise the size bound.
