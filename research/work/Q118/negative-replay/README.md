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
The aggregate joins those lists with another `rfl` theorem. Thus the proof
subjects are in the exact order of the negative rows in the exporter output.
The Python input check independently verifies 27,724 distinct raw terms.

The certificate proof is unrestricted: each theorem starts from an arbitrary
`Positive.Typable` context, reconstructs `RawLaws`, derives equalities with
`arrowInj`, and closes the exported odd signed walk with
`Q112GraphThirteen.noOddSignedCycle`.

## Export receipt

The replay used `/tmp/q120-final15.jsonl`:

```text
SHA-256: 18abab5c567bc7c083d20b09146308d976f77cda51ff58f75304ab79082d8588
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
reconstruct their own source equalities and use the selected signed walk.

## Reproduction

From the repository root, regenerate the export and temporary Lean sources:

```sh
python3.12 -B research/work/Q118/negative-replay/certify_fifteen.py \
  --export /tmp/q120-final15.jsonl \
  --out-dir /tmp/q118-negative-replay
```

If the export does not exist, the script runs
`research/work/Q118/scout.py 15 --show-terms` to create it. The script fails
on a changed negative count or duplicate raw subject.

The following replay uses at most four Lean jobs at once. The repository's
compiled library is read-only; all generated `.lean`, `.olean`, `.ilean`, and
logs are under `/tmp/q118-negative-replay`.

```sh
cd formal
tmp=/tmp/q118-negative-replay
repo=$PWD
find "$tmp/formal/Problem5/Work" -maxdepth 1 \
  -name 'Q118NegativeFifteenPart*.lean' -print0 | sort -z |
  xargs -0 -n1 -P4 sh -c '
    repo="$1"; src="$2"; stem="${src%.lean}"
    LEAN_PATH="$repo/.lake/build/lib/lean:$repo" \
      lean --root=/tmp/q118-negative-replay/formal "$src" \
      -o "$stem.olean" -i "$stem.ilean"
  ' sh "$repo"
```

For the aggregate, place the checked repository `.olean` files on the search
path before the temporary part directory. Then run:

```sh
LEAN_PATH="$tmp/formal:$repo/.lake/build/lib/lean:$repo" \
  lean --root="$tmp/formal" \
  "$tmp/formal/Problem5/Work/Q118NegativeFifteen.lean" \
  -o "$tmp/formal/Problem5/Work/Q118NegativeFifteen.olean" \
  -i "$tmp/formal/Problem5/Work/Q118NegativeFifteen.ilean"
```

On the recorded run, all 64 parts and the aggregate exited successfully with
empty diagnostic logs. The generated source contains no `sorry`,
`native_decide`, or new axiom. The temporary proof tree occupied about 2.8 GB
after kernel replay.

This is the negative subject certificate only. It does not prove that every
size-15 term is covered by the residual partition, and it does not classify
the 642 graph-positive subjects.
