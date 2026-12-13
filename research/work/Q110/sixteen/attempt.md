# A restricted size search

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7674784988).
Base 85c491dd891ff87f93a9b8f4d5cd02b80efaa638. 13 December 2026.

## Route

Open the maximal lambda prefix. A bare variable contradicts C166. Split
the remaining application at its left size. Generate each child at the
actual prefix depth and check C165 and C166 there. Check the immediate
head condition on the pair. Reclose the prefix without moving any
variable. Prove in Lean that a shortest closed separator belongs to
the resulting buckets. The converse is unnecessary.

Compare sizes 15 and 16 with the independent recurrence. At size 15
compare the actual residual terms to the existing C160 export filtered
with a separately implemented predicate. Apply the unchanged Q110 tests
to the survivors. Record results of the signed graph test separately.
No size bound follows from this run.

[Extension](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7674863411).
Use the original Q039 and Q061 expansions at redexes under arbitrary
local binders. First restrict the source to the empty context so a
contraction remains closed. In the erasing case use minimality on the
argument itself only when it is closed at the site. Test both a local
erasure with an open operand and a closed erasure. Apply the filter
after the two typing tests to preserve the first census as a control.

## Proved coverage for least terms

The [generator](../../../../formal/Problem5/Work/Q110Sixteen.lean) uses
actual binder distances at depth k. A first application has left size i
and right size n-k-i-1. Both are positive. If the function is a lambda,
its parameter must occur at least twice and its operand cannot be a
variable. If it is an application, check its children recursively using
C166. A variable in function position fails. Both children must also
pass C165. The proof uses memTermsAt separately on each scoped child.
The all-lambda projection case contradicts notProjection.

[Additional cuts](../../../../formal/Problem5/Work/Q110SixteenCuts.lean)
apply under any binder. First restrict the original positive derivation
to the empty environment, then use subject reduction. This gives closure
of the contracted syntax. Exact linear expansion applies to a parameter
used once. For a variable argument Q061 allows arbitrary multiplicity.
For an erased closed argument, invert the original source derivation at
the site. The argument is smaller and closed, so minimality gives it a
target typing. Closed weakening then supplies it in every required local
environment. These implications preserve separation while reducing size.
They do not justify erasure of an arbitrary open argument.

## Computational results

Run from the root with Python 3.12 and Lean 4.33.1. Use the existing
C160 JSONL for the optional size-15 comparison. Each process uses one
Lean worker with a ten-minute CPU limit per process.

```sh
python3.12 -B research/work/Q110/sixteen/restricted.py 15 --control "$export_path"
python3.12 -B research/work/Q110/sixteen/restricted.py 16
```

The variable `export_path` denotes the export file from the
[Q118 instructions](../../Q118/negative-replay/README.md). Add `--show-terms` to
emit the remaining records. An unexpected graph verdict or a failed
check stops the run. Only a completed run supplies totals.

| Stage | 15 nodes | 16 nodes |
| --- | ---: | ---: |
| All closed terms | 12,190,623 | 58,083,923 |
| C165 and C166 survivors | 286,051 | 1,372,734 |
| First typing test succeeds | 272,809 | 1,301,261 |
| Second typing test succeeds next | 1,394 | 8,316 |
| Residuals before redex cuts | 11,848 | 63,157 |
| Negative after cuts | 5,459 | 26,995 |
| Graph-positive after cuts | 280 | 1,435 |

For size 15 the exact residual set before redex cuts matched the original
C160 export after an independent binder-level filter. The control converts
index i at depth d to level d-1-i. At both sizes the total agreed with
the [independent recurrence](../head/combined.py). Python recomputed the
redex cuts on every residual. SHA-256 over the ordered compact JSON term
lines before cuts, with trailing newlines, was
`d6545240b16c27c5a0074b0edaf3c71bd3375d0726e3db89018253d72331020b` at 15
and `5275ade0ae97aaa2aa1ce00d57cbcd2087b6d4f4445e36e136c032d835e7769d` at 16.

The surviving graph-positive size-16 terms have 1 to 5 conflicting heads,
with counts 3, 523, 682, 213 and 14. The first 526 fall under the
two-conflict theorem if the computed annotations are certified. This
does not decide the other 909. Negative walks were checked for continuity
and odd input parity in Python. They still require exact source proofs.

The membership result is universal for **least closed separators**.
The numbers are computational. A stronger bound needs certificates,
a kernel proof covering all buckets at 16 and exclusion at every smaller
size. The signed-graph verdict alone does not prove target typability.
