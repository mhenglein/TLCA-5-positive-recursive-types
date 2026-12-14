# Checking all 17-node candidates for minimality

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7682721820).
Base e99a55b. Keep the C176 theorem and C175 certificates intact.

A hypothetical size-17 separator is least by C176. Strip the leading
lambdas. Split on their number and the size of the function of the first
application. Prove that the traversal visits every possible assignment
or has a proof that it cannot separate. Use C165, C166, C167 and C171
before the expensive tests, with a uniform typing argument when possible.
For the rest try the two earlier tests or check the full term at an
indexed hit. Compare both subject lists with C175 in Lean, in order.
Check omitted-table controls. Join all split proofs and apply the C175
source and target results. An interrupted kernel decision or unproved
split leaves the global bound unchanged. The scanner and digests alone
prove no coverage claim.

## General proof

The five-node [duplication lemma](../../../claims/C177.md) applies to a
subterm of any smallest closed separator. It implies a lower bound of
six for the operator after the prefix. At size 17 the split has
k prefix lambdas, one application, i nodes on the left and 16−k−i
on the right. Closure rules out k = 0 with a one-node right side.

The [traversal](../../../../formal/Problem5/Work/Q110CoverageSeventeen.lean)
uses the following tests.

1. Before the first local lambda, exclude variable operators. A lambda
   operator must duplicate its binder and cannot have a variable argument.
   At any depth, an immediate redex with a variable argument is impossible.
2. Use the Q118 depth theorem on the whole shape if it succeeds. Otherwise
   fill in the indices. In a duplicating body, track how many occurrences
   are still required. If n are needed at an application, ask its left
   child for at least n minus the number of leaves on the right. After
   filling the left child, subtract its actual count from n. Both
   subtractions saturate at zero. At a leaf, require the designated index
   if exactly one use remains. At zero, check every in-scope index.
3. At each application check the repeated head inequality of C171.
   Inside local lambdas, apply the redex cuts of C167 and the local
   argument test of C170. The latter implies the earlier projection
   restriction. No restriction on surface heads propagates through
   a local lambda.
4. Try the first typing test, both lookups and then ordinary typing.
   The order avoids unnecessary unification. Lean proves equality
   with the Q118 disjunction. A successful lookup compares the full
   raw term, even at an exact numerical key match.

The [batch proof](../../../../formal/Problem5/Work/Q110CoverageSeventeenBatch.lean)
checks groups of literal shapes. It also checks the equality between
their concatenation and the generated list for that split. A one-group
split checks the generated list directly. An initial pilot using implicit
definitional equality reached 4.38 GB and was stopped. An explicit
kernel decision on the list equality brought peak memory for the same
six-prefix pilot down to 1.74 GB. That pilot used just the first test
and is separate from the final row proofs.

## First checkpoint

The general theorems, indexed tables, omission controls and ordered
equalities passed Lean 4.33.1 kernel replay. The positive equality uses
no axioms. The negative equality and the three main traversal theorems
use only propext, Classical.choice and Quot.sound. The two list lemmas
and test reordering use only propext. The original C175 and C176 inputs
were reused without regenerating any typings or exclusions.

At this checkpoint the general implication still needed its finite
premise. The files for the 15 prefix lengths and 16 operator sizes
per length include empty splits. The index proofs alone do not
establish coverage. The later [completed replay](#completed-replay) discharges this obligation.

## Reproduction

Use the same pinned compiler for all three earlier outputs. Keep the
directories referenced by their symbolic links. See the [size-16
replay](../coverage-sixteen/attempt.md) and the [two C175
replays](../tables-seventeen/attempt.md). From a clean checkout with
a fresh output path, run

```sh
LEAN_NUM_THREADS=1 nice -n 14 python3.12 -B research/work/Q110/coverage-seventeen/replay17.py \
  "$scan/size17.jsonl" "$sixteen" "$target17" "$negative17" "$out"
```

Here `scan` contains the C175 input, `sixteen` contains the completed
C176 coverage run and the other two inputs are the C175 target and
negative runs, respectively. The last argument must be outside the
checkout. This is a separate, lengthy replay. The normal formal build
checks only the general lemmas.

## Interim replay record

At a29308f, all 64 generated or copied proof sources matched an
independent regeneration from the existing export. Hashing each
filename, one zero byte and its contents in filename order gave
`23e5f4612a32deeb492ad7cb24b0e9886c4cd6bc1f7e652b1e0d160a0d8ec1c4`.
This is a consistency check only. The 194 input modules from the
C176 replay and the 65 and 58 from C175 matched the corresponding
prior files. The strengthened C176 manifest check accepted the
original and rejected a missing replay.

Every prefix row from 14 down to 5 passed compilation and independent
kernel replay. So did the split with zero leading lambdas and a
six-node operator. Prefix rows 0 through 4 still require completion.
No row uses the later projection theorem C178. The result for arbitrary
sizes remains 17–24 at this checkpoint.

## Splitting the two longest operators

The single-prefix row with a fourteen-node operator hit the local
5,400,000 KiB guard during elaboration. This interrupted attempt is
inconclusive. The [replacement](Q110WideSeventeen.lean) handles just
the two cases with i = 14. For either k = 0 or k = 1, separate the
operator list into lambdas and fourteen application lists, one for
each possible left child size from zero to thirteen. Empty lists are
allowed. The theorem `wide` distributes filtering and pairing over
concatenation and reassembles the original bucket. Within each piece
the same grouping and kernel equality check apply as before. The
other 62 source files and all their decisions are unchanged. The
65-file digest after this change is
`49dd802dc559ec82ca24f9785a2c0cd83ddfd3aefc85ce202a7c8ce6079ceac2`.

## Completed replay

The final combination at 9e01453 uses the new [20-node
witness](../../../claims/C182.md). The other 64 modules match the
wide version above. The final 65-file digest using the same convention
is `4b3575fe6a8c570dc65e2c0bb27e10d906ec6c8a37a2ad66a22d1dff08385cf3`.
All 65 names have successful compilation and kernel replay records.
An earlier scratch invocation missed a leading zero in a filename.
It made no decision and was repeated with the generated names.

Both wide cases passed. With k = 1 the replacement compiled at a
sampled peak of 3,255,040 KiB. With k = 0 compilation used 5,051,088 KiB
and kernel replay used 4,269,728 KiB. Each worker used one Lean thread.
The proof does not depend on these memory estimates.

The final module was built and kernel-replayed again with a clean
dependency build and the same 64 checked intermediate modules. These
were compared byte for byte. Both environments gave identical
statement readbacks and matched the 22 expected axiom sets listed in
[replay17.py](replay17.py). The five public results of
[Q110SizeSeventeen](Q110SizeSeventeen.lean) use only propext,
Classical.choice and Quot.sound. Neither replay re-inferred the
earlier certificate tables. The C176 source manifest checks identity
of the sources. It is not by itself a proof that an arbitrary binary
was built from them. Use the cited C176 replay to obtain those inputs.

The conclusion is [C180](../../../claims/C180.md). Every closed
positive term through size 17 is typable on the same syntax in Fω.
The separate [18-node proof](../../../claims/C183.md) attains the bound.
