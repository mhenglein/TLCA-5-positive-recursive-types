# Q118 coverage proof outline

13 December 2026, Q118 coverage session on `codex/tlca5-q118-coverage`.
Base `512e7fe7ff105e71fcb361ee328d7f988ece6deb`. [Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/120#issuecomment-7672970171).
Completed. [Universal theorem](../../../claims/C172.md). Interim checkpoints below record the order of the work.

## Exact question

For every raw term m with Q001Basis.InScope 0 m and Q039LinearExpansion.nodes m = 15,
prove that Q110FiniteTyping.covered or Q110OrdinaryEleven.ordinary succeeds, or m
is in Q118Positive.terms or Q118NegativeFifteen.negativeCases. The intended
corollary takes any positive typing and gives an unrestricted Curry Fω typing
of the identical term. C155 covers smaller terms and C144 supplies the upper bound.

## Construction and proof route

1. Strip k initial lambdas. A variable requires k = 14. Otherwise split the
   remaining 14-k nodes between a nonempty operator and a nonempty argument.
   Induct on syntax to cover unlabelled shapes. A leaf at depth d admits exactly
   indices 0 through d-1. A lambda increments d. Applications take all pairs
   at the same d. An empty range has no witnesses.
2. Speed up the first test without changing the statement. Give each possible
   result a bound on the number of bottom arguments needed to reach bottom.
   Bottom has bound zero. A lambda increases the bound by one. A literal lambda
   in function position uses the inferred argument as a new variable. Else
   apply bottom to anything or a function to bottom. Use a maximum for all
   accessible variables. Prove success entails Q110's own inference succeeds.
   On failure, check every filling. No converse is required.
3. Search the residual tables by the original generator order. Require equality
   of the actual term at success. Prove every hit belongs to the corresponding
   list and identify those lists with C159 and C160 in Lean. Incorrect ordering
   can prevent completion but cannot admit a foreign term.
4. Use kernel decisions on bounded parts, then prove concatenation and
   exhaustion. Apply coveredSound, ordinarySound, typable or excludedAll
   according to the verified branch. No claim about completeness of either
   typing algorithm or exclusivity of the four classes is needed.

## Falsification and review

Test projections, empty depth, both extremes of operator size, redexes that
return projections, and an omitted residual. Require a clean Lean 4.33.1
kernel replay, axiom audit and independent review of hypotheses and boundaries.
Unfinished checks or resource limits leave the minimum at 15 through 24.

## Standing publication task

For each paper revision, keep the editable LaTeX, dependencies, matching PDF,
direct README links and build command on the public default branch. Rebuild
from clean source, inspect all pages, check attribution and proof scope, and
verify the exact files and links on GitHub before reporting publication.
Keep provisional minimum-size work separate from the established existence proof.

### Initial paper readback before the [journal revision](../../../../paper/separation.tex)

On 13 December 2026 GitHub reported public `main` at `512e7fe7ff105e71fcb361ee328d7f988ece6deb`.
The [LaTeX](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/paper/separation.tex)
and [PDF](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/paper/separation.pdf)
matched the local Git objects, as did the README and paper check script.
The paper uses an inline bibliography. The README links both files and gives
`python3 scripts/check_paper.py`. A partial source export missed C144, which the
paper links. The full clean Git archive passed that command with Tectonic 0.17.0
and access to the pinned Git history. All four rendered pages were inspected.
The paper proves existence with 28 nodes and mentions the verified 24-node
example. It makes no assertion of minimality.

## Reproduction and interim evidence

Use Python 3.12 and Lean 4.33.1. For a clean rebuild use a fresh
checkout with no formal/.lake directory. The script respects existing
Lake caches. The dedicated command below checks the finite rows and
final theorem separately from the ordinary Lake build and its axiom
audit. The second command needs a fresh output
directory. Reuse the original replay and JSONL if present. The first command
costs a full scan and 65 module checks on a fresh machine.

```sh
work=$(mktemp -d)
LEAN_NUM_THREADS=1 python3.12 -B research/work/Q118/negative-replay/replay.py \
  --export "$work/census.jsonl" --out-dir "$work/negative" --jobs 1
python3.12 -B research/work/Q118/coverage/check.py \
  "$work/census.jsonl" "$work/negative" "$work/coverage"
```

The fresh scan matched C160's SHA-256. The depth shortcut leaves 2,375,949
assignments to check individually. This is a planning count only. The
four coverage helpers compiled and passed independent kernel replay. The
axiom readback for depthSound, verifiedSound, exhaust and classify used
propext and Quot.sound. The lookup lemma used only propext.
[First review](../../../../reviews/q118-coverage.md).

Status remains UNKNOWN until all row checks, list equalities, final
composition, kernel replay and axiom audit pass. The current bound is 15 to 24.

### Intermediate replay checkpoint

The index modules passed kernel replay. In a separate check Lean compared
all indexed positive terms with Q118Positive.terms by definitional equality.
For both the positive and negative lists the first and last terms passed
the full test and failed when the corresponding index was removed. These
four controls catch accidental bypasses, but are not a coverage proof.

The C160 replay of 64 negative batches and their aggregate passed.
Q118IndexExact then proved both list equalities in Lean, including the
order of the original batches and all hypotheses used for membership.
Its kernel replay passed. The helper audit also covers joinChunks (the
three standard axioms) and bucketOfChunk (only propext).

The rows for k = 4 through 12 have passed both compilation and kernel
replay. In a separate partial test the target implication compiled
conditionally on the remaining rows. This is no substitute for those
decisions. The four largest rows and the final combined theorem are
still pending. The claim on #120 remains active.
[Integration scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/120#issuecomment-7673766671).

### The row with no leading lambdas

The next two rows, k = 3 and k = 2, passed. The k = 1 replay
was still running when the final row was prepared. At k = 0 a
one-node left or right operand has no in-scope assignment. The
[empty-side proof](Q118Zero.lean) establishes both entire buckets
symbolically. All other splits use the same kernel decisions.

A first attempt to unfold the whole list for the right side hit the
kernel recursion limit. The repair takes apart membership before
reducing just the singleton operand. Both lemmas passed leanchecker
and use only propext and Quot.sound. A comparison with the original
generated sources found a change only to the unstarted zero row.
The proof and tests for every other row were left in place.

## Final replay

Lean 4.33.1 checked every row from k = 12 down to k = 0, the
projection case and both exact table equalities. The kernel replay
of row 1 was interrupted after compilation. It was restarted from
the completed module. No incomplete replay was counted as a pass.
The combined module imports every row. No row hypothesis remains.
All 17 expected axiom sets matched. The six final theorems use
propext, Classical.choice and Quot.sound.

The checked source at e7575cb was run in stages, reusing the completed
C160 replay. Regenerating only the index and row sources reproduced
their bytes. The 25 staged files, including Q118Zero.lean and
Q118SizeFifteen.lean, have SHA-256 `fb4c2f24559ff4a0c34c72e6e6d452ad6b711d27435e786b313681f4077119e2`.
Hash the sorted filenames, each followed by a zero byte and the file
contents. This is a reproducibility check. Exhaustion comes from
[the Lean proof](Q118SizeFifteen.lean). Only the four general helpers
are part of the ordinary formal build.
