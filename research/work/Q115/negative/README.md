# Size-14 negative certificates

This directory owns the negative half of issue #117.  It certifies every raw
size-14 subject whose signed source graph contains an odd input cycle.

## Exact export

The generator rebuilds the current finite residual export before writing any
Lean source:

```sh
python3.12 -B research/work/Q115/negative/certify_fourteen.py --write
```

The export has 12,706 residual subjects.  Its checked classification is:

| verdict | count |
| --- | ---: |
| ordinary typing | 7,711 |
| negative signed cycle | 4,897 |
| positive recursive candidate | 98 |

The 4,897 negative subjects are distinct.  Their shortest certified odd walks
have lengths 1 through 8, with counts `1382, 2665, 613, 193, 37, 5, 1, 1`.
The generator preserves the export order and fails if the expected count or
distinctness check changes.

## Lean interface

`formal/Problem5/Work/Q115NegativeFourteen.lean` imports 16 independently
replayable proof parts.  The public declarations are:

- `negativeCertificates`: the exact list of subtype proofs;
- `negativeCases`: the exact 4,897 raw terms, derived from that proof list;
- `negative`: a Boolean certificate-backed membership test;
- `negativeSound`: a successful Boolean test implies `¬ Positive.Typable`;
- `negative_iff_mem`: the Boolean test is exactly membership in `negativeCases`;
- `excludedAll`: every listed subject is not positively typable;
- `negativeCases_length`: the table has exactly 4,897 subjects.

Each part reconstructs `RawLaws` from `Q038SourceSemantics`, derives equalities
with source lookup equations and `arrowInj`, transports the resulting raw
arrows, and closes the exported odd walk with the public
`Q112GraphThirteen.noOddSignedCycle` theorem.  Thus the exclusion is valid in
every positive typing context; no fixed environment or finite type model is
assumed.

## Kernel replay

Replay the source check and then build the parts sequentially to bound peak
memory:

```sh
python3.12 -B research/work/Q115/negative/certify_fourteen.py
cd formal
lake build Problem5.Work.Q115NegativeFourteenPart00
for p in 01 02 03 04 05 06 07 08 09 10 11 12 13 14 15; do
  lake build Problem5.Work.Q115NegativeFourteenPart$p || exit 1
done
lake build Problem5.Work.Q115NegativeFourteen
```

The 16 parts and the aggregate module all passed Lean 4.33.1 kernel replay.
The generated source contains no `sorry`, `native_decide`, or new axioms.

The 98 positive-recursive rows are intentionally not classified here.  They
are the remaining candidates for the positive/Fω side of issue #117.
