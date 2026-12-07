# Size-15 negative replay

This record covers the negative half of Q118/#120. It certifies every exact
size-15 residual subject whose signed source graph has an odd input cycle.
Generated Lean sources and build artifacts stay outside the repository.

## Result

The checked export contains 27,724 distinct `negative_cycle` subjects. The
replay generated 64 parts: 63 parts of 434 certificates and one part of 382.
Every part passed Lean 4.33.1 kernel checking. The aggregate also passed and
provides:

```lean
Problem5.Work.Q118NegativeFifteen.negativeCases_exact
Problem5.Work.Q118NegativeFifteen.negativeCases_length
Problem5.Work.Q118NegativeFifteen.negativeSound
Problem5.Work.Q118NegativeFifteen.negative_iff_mem
Problem5.Work.Q118NegativeFifteen.excludedAll
```

Each part has an independently emitted raw-term list and a kernel-checked
`subjects_exact : certificates.map Subtype.val = exportedSubjects := rfl`.
The aggregate uses these 64 equalities and the list append laws to prove the
same identity on the combined list. It adds the 64 checked lengths to prove the
total. The proof subjects occur in the exact order of the negative export rows.
The Python input check independently verifies 27,724 distinct raw terms.

The first combined proof expanded all 27,724 table entries during replay.
On the same Mac, `/usr/bin/time -l` recorded 9.74 GB of peak resident memory
for that kernel check and 0.93 GB for the proof that composes the 64 batches.
Both runs used Lean 4.33.1 and the same compiled batches.

The certificate proof is unrestricted: each theorem starts from an arbitrary
`Positive.Typable` context, reconstructs `RawLaws`, derives equalities with
`arrowInj`, and closes the exported odd signed walk with
`Q112GraphThirteen.noOddSignedCycle`.

## Export receipt

The replay used `/tmp/q120-final15-canonical.jsonl`. The digest covers the exact
newline-delimited JSON records and excludes the scout's human-readable census
summary:

```text
SHA-256: c60f7ef5fd68f8787e359b80f6285c7a22dbd273f953cf7ff4c9f681fd6fd094
JSON rows: 28,366 (27,724 negative and 642 positive-recursive)
Negative rows: 27,724
Distinct negative raw subjects: 27,724
```

The scout's reported odd-walk lengths for the negative rows were:

```text
1: 7450, 2: 14490, 3: 4350, 4: 1020, 5: 326,
6: 68, 7: 11, 8: 7, 9: 1, 10: 1
```

These are exporter walks, not a shortest-walk claim. The Lean certificates
reconstruct their own source equalities; the independently reconstructed
cycle may differ from the scout walk. The raw subjects remain exact.

## Reproduction

From the repository root, run the complete isolated replay with one command:

```sh
python3.12 -B research/work/Q118/negative-replay/replay.py \
  --export /tmp/q120-final15-canonical.jsonl
```

The runner creates a fresh `/tmp/q118-negative-replay-*` directory, builds
`Q112GraphThirteen`, copies the checked Lean library into that output's import
root, generates the sources, compiles all 64 parts with four jobs, compiles one
aggregate, and invokes the pinned Lean 4.33.1 `leanchecker` once for every
part and once for the aggregate. It preserves `replay-receipt.json` and all
compile/checker logs in the fresh output. Pass `--out-dir` to choose the
fresh directory explicitly; it must be empty.

The runner hashes only the newline-delimited JSON records, not the scout's
human-readable summary. It rejects a same-count export with any other hash.
The required record hash is
`c60f7ef5fd68f8787e359b80f6285c7a22dbd273f953cf7ff4c9f681fd6fd094`.

To regenerate only the export and temporary Lean sources, use:

```sh
python3.12 -B research/work/Q118/negative-replay/certify_fifteen.py \
  --export /tmp/q120-final15-canonical.jsonl \
  --out-dir /tmp/q118-negative-replay
```

If the export does not exist, either script runs
`research/work/Q118/scout.py 15 --show-terms` to create it. The script fails
on a changed negative count or duplicate raw subject.

The repository's compiled library is read-only. The runner copies it into the
fresh output's import root, so no manual symlink or path preparation is needed.
All generated `.lean`, `.olean`, `.ilean`, and logs are under that output.

On the recorded run, all 64 parts and the aggregate exited successfully. The
64 compile logs and 65 checker logs were empty; the prerequisite log contained
only Lake's normal successful-build line. The generated source contains no
`sorry`, `native_decide`, or new axiom. The improved one-command replay was
rerun in `/tmp/q118-negative-replay-fresh-20261207` and finished `PASS` at
`2026-12-07T14:00:46Z`. Its `replay-receipt.json` records the 64 part
compilations, 64 part checker passes, one aggregate compilation, and one
aggregate checker pass. The fresh output occupied about 3.2 GB because it
copied the checked prerequisite library into its isolated import root.

This is the negative subject certificate only. It does not prove that every
size-15 term is covered by the residual partition, and it does not classify
the 642 graph-positive subjects.
