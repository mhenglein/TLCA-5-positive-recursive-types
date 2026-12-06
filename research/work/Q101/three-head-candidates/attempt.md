# Q101 candidate search checkpoint

## Result

No three-conflict positive witness was found in the checked inverse-beta
neighbourhood of `(2 2) K`.  This is a bounded negative result only.  It does
not rule out a deeper beta expansion or a different strict-System-F control.

The base subject is the closed term

```text
(λf x. f (f x)) (λf x. f (f x)) (λx y. x)
```

The Q071 relational quotient reports `positive_recursive` and exactly four
least producer conflicts.  Its conflict edges are

```text
1 → 0,  2 → 0,  2 → 3,  3 → 0
```

The two candidate middle heads are classes `1` and `3`; both have edge
`(0, 0)`.  Merging only those two would leave three heads, but the merge is
not forced by the original syntax.

## Checked expansions

`debruijn_expansions.py` enumerates capture-safe inverse-beta expansions in
de Bruijn syntax.  It checks every generated redex by the same substitution
operation used by the source representation, then runs the Q071 source and
least-conflict checker.  A selected argument occurrence may lie under a
different number of local lambdas from another selected occurrence: the
enumerator compares each occurrence after undoing its depth-dependent shift.
This covers cross-depth aliases that the first checkpoint did not test.

The bounded breadth-first control starts from 22K and continues only through
source-positive rows.  Duplicate syntax is removed between depths.

| expansion depth | unique rows | source result | positive frontier | positive rows with 3 conflicts |
| ---: | ---: | --- | ---: | ---: |
| 1 | 47 | 45 positive with 5; 2 negative-cycle | 45 | 0 |
| 2 | 1,366 | 1,334 positive with 6; 32 negative-cycle | 1,334 | 0 |
| 3 | 34,697 | 33,614 positive with 7; 187 positive with 6; 16 positive with 5; 880 negative-cycle | 33,817 | 0 |

The raw one-step generator emits 48 rows (two duplicate syntax paths), all
46 positive rows having five conflicts.  The obvious alias
`(λq. q q) TWO` is one of the two negative-cycle rows.  Its graph contains an
odd input self-loop, so it cannot be used to identify the two copies of `TWO`.

The separate `search_expansions.py` control also checks unused closed-identity
redexes and one-use named aliases; it reports 19 unused positive rows with the
original four conflicts and 20 one-use positive rows with five conflicts.
The de Bruijn search covers one-use and repeated-factor aliases.  A repeated
factor is allowed only when the moved argument is capture-safe; all selected
factors are an antichain and all beta contractions are checked definitionally
by the Python de Bruijn reducer.  The result remains a bounded UNKNOWN, not a
universal no-three-head theorem.

## Kernel checkpoint

`Q101WitnessAlias.lean` proves the exact local obstruction:

* `selfAliasReduces : Beta selfAlias Term.twoTwoK`;
* `selfApplicationRedexExcluded : ¬ HasType g (.app (.lam (.app (.var 0) (.var 0))) u) t`;
* `selfAliasExcluded : ¬ HasType [] selfAlias a`.

The proof uses `Q038SourceSemantics.sourceEquations` and `noInputLoop`, not a
finite graph search.  Therefore the direct self-alias route is ruled out in
every context, while the bounded search remains explicitly UNKNOWN for all
other expansions.

## Reproduction

From the repository root:

```bash
python3.12 research/work/Q101/three-head-candidates/debruijn_expansions.py
(cd formal && lake env lean Problem5/Work/Q101WitnessAlias.lean)
```
