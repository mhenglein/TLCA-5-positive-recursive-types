# Independent review of the Q120 stream proof

Two independent Codex readers examined `62b42290db89e660055fcbdd6eefe16c40177b8c`
relative to `652b09a54974336dbb0dd7d82d5602b94724a01b`. One checked
the proof and imports. The other checked the proposals and measurement
code. Neither found a blocking proof issue. [Replay status](RESUME.md)
is reported separately.

## Proof review

For an arbitrary size-18 closed separator the original coverage argument
supplies candidate membership once the lower bound is available. The
original kernel proof retains members satisfying `IsAnswer`. The
[new retention proof](Q120Stream.lean) has the same qualification.
Dropping the depth test preserves each uniformly hard shape. Success on
the open body gives a derivation in the empty kind context with bottom
for every prefix variable by `inferSound`. Mapping the interpretation
over the replicated list and applying `closeBottom` gives an Fω typing
of the identical closed term. A separator therefore survives. This
one-way implication suffices. No equality of residual lists is assumed.

The paired traversal accepts two empty lists and rejects mismatched
tails. For a nonempty pair it applies `Q120Hints.solve` to the actual
head term with its proposed hint. The tail follows by induction.
The [reader](Q120Data.lean) constructs expressions for Lean to check.
Stopping the merge search early only changes the data proposed.
Every accepted merge must still have equal heads. The walk must
use legal edges, return to its start and have odd input parity.
Strict certificates must erase to the given term and pass inference.

The [original join](../join.py) still requires the actual piece count
and every piece equality, including empty pieces. An empty split must
be empty for the original generator. The rows cover all 11 × 16 pairs.
The [padding proof](../../../../formal/Problem5/Work/Q120Padding.lean)
uses leastness only before adding lambdas. Old scope rules out newly
reachable prefix variables. Inversion would transfer target typing
back to the original term. W uses its outermost binder, and V is an
application. Neither can arise by adding an unused outer lambda.

The [final module](../Q120Complete.lean) retains both directions for
an arbitrary raw term, unrestricted target contexts and kinds, the
named comparison, the lower bound, global leastness, two distinct
witnesses, counts and the common reduct. The reader found 160 original
project modules in the import closure, with no new assumptions, proof
holes, unchecked native decisions or earlier lower-bound tables.

## Independent certificate diagnostic

The second reader sampled every 31st word in the pinned export starting
at offset 0 and ending at 188604. Both proposers gave identical tags
on 6,085 words, including 3,498 negative, 2,579 strict and 8 unary cases.
The reader assigned sites using twice the prefix position minus the
number of application ancestors, with binder lookup for variables.
Union–find decomposition of equal-headed arrows and transitive closure
on two parity copies identified exactly the sampled negative cases.
A separate decoder checked both sets of merge and walk traces and
rejected 13,992 mutations, four per negative word. Each mutation
prepended an unequal-head merge, changed the start to 36, prepended
an out-of-range move or flipped the last direction. Of the traces,
1,284 changed. Each changed trace used fewer merges.

A separate named-binder interpreter checked erasure, argument type
equality up to renaming and substitution for both sets of strict
certificates. A set-valued implementation of the unary derivation
rules found roles for all eight unary cases. The sample contained no
direct cases. A separate full-list lookup found all 25 distinct direct
subjects exactly once and both proposers classified each as direct.
W and V occurred at zero-based word offsets 58317 and 124082.

| Sample count | Original | Stream |
|---|---:|---:|
| Merges | 14,106 | 9,355 |
| Walk steps | 7,195 | 8,096 |
| Generalizations | 6,678 | 922 |
| Instantiations | 11,885 | 1,956 |

These were in-memory diagnostics. No sampled result is a proof premise.
The [Lean controls](Q120Controls.lean) exercise both direct witnesses,
omissions, wrong evidence, bad merges and malformed walks.
[controls.py](controls.py) checks truncated and invalid encodings
and the two checker axiom lists. The reader recomputed the pilot totals
and recommended rejecting incomplete CPU logs in the run comparison.
[compare_runs.py](compare_runs.py) now requires both Darwin timing fields.

## Independent readback after replay

At `dc7bac5c31e12635eae73190a42d9921209da4f3` a reader recomputed
both source digests and compared all 160 common objects in the clean
library and both replay trees. All 280 project modules were reachable
from Q120Complete. The reader matched the ordered sequence of 117,979
shapes and prefix lengths against the pinned export. All 345 block
namespaces appeared once in the joins, in order. There were 279 piece
equalities, 62 length checks, 114 whole-split emptiness checks and
3,913 batch decisions. Together these give 4,368 kernel decisions.
All 188,635 decoded hint tags had the reported totals. Both witness
offsets carried direct hints.

The reader recomputed the full stream timings, peak memory and
instruction counts from all 240 phase logs. The 55 primary and 65
supplementary kernel checks were disjoint and covered every compiled
module. The Python queue interruption left no failed or missing Lean
check. The final source matched the base byte for byte. All nine
statements and axiom lists had the expected scope. The old timing
attempt had only 420 compilations, so it cannot supply a full
comparison. See the [matched inputs and limits](RESUME.md#matched-partial-comparisons).

For the partial timing comparison the reader independently recovered
exactly the 33 complete batches and 41 original block IDs from the 75
available certificate modules. The old and new shapes agreed in order
with the export. The 76,977 tags also agreed, with 41,900 negative,
34,964 strict, 110 unary and 3 direct. W and V are outside this sample.
The reader checked all 82 original and 35 stream module receipts and
recomputed the 46.50% CPU reduction including both new helpers.
