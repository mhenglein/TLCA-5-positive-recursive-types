# Q116 pruning exclusions

This directory certifies the 40 pruning subjects supplied by the coordinator
for issue #118.  The source file is `/tmp/q117-prune-neg.json`, a JSON array
with 40 distinct raw `Term` trees.  Their node counts are:

```text
13: 5, 14: 2, 15: 7, 16: 7, 17: 4, 18: 9, 19: 1, 20: 4, 22: 1
```

## Reproduction

The generator delegates every source-equation proof to the existing checked
Q112 helper `research/work/Q112/coverage/certify_thirteen.py`:

```sh
python3.12 -B research/work/Q116/negative/certify_pruning.py \
  --input /tmp/q117-prune-neg.json --write
cd formal
lake build Problem5.Work.Q116PruningNegative
```

The generator checks that the input is a JSON array of exactly 40 distinct
subjects.  It emits 40 raw source declarations and derives the public `terms`
list from their subtype certificates, avoiding a second independent table.

## Lean interface

`Problem5.Work.Q116PruningNegative` exports:

- `terms : List Term`, the exact 40 pruning subjects;
- `terms_length : terms.length = 40`;
- `excluded {m} (h : m ∈ terms) : ¬ Positive.Typable m`.

Each exclusion quantifies over every positive source typing context.  The
proofs reconstruct `RawLaws`, use source lookup equations and `arrowInj`, then
close an odd signed walk with `Q112GraphThirteen.noOddSignedCycle`.

## Kernel result

`lake build Problem5.Work.Q116PruningNegative` passed Lean 4.33.1 kernel
replay.  The generated file contains no `sorry`, `native_decide`, or new
axioms.
