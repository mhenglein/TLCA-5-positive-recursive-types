# Q120 replay simplification

[Issue #125](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/125).
Base and initial main are `652b09a54974336dbb0dd7d82d5602b94724a01b`.
Work only on `codex/tlca5-lean-simplification-20261214` in this directory.
Keep the [baseline](../kernel.md) and the [last module](../Q120Complete.lean) unchanged.

## Route

For each original batch of shapes at prefix length k, consume exactly one
Q120Hints hint per term in the concatenation of Q120Kernel.remaining k.
Induct over the list to prove Q120Kernel.Resolved. Missing, surplus and
failed hints must reject. For whole families, test whether an empty
operator enumeration avoids work, and compare on the same inputs. Preserve
the original proofs of coverage, exact piece joins and all 176 splits,
padding, both witnesses and the named and indexed equivalences. The
untrusted proposers may change representations. Every finite claim needs
kernel reduction. Test bad merges, wrong evidence and omissions.

## Initial checkpoint

The general library is building. Profile matched generation and certificate
modules on the pinned export first, including blocks 0123 and 0226. Then
compare candidate proofs and resource use before selecting a full run.
No new finite result claimed. Keep all generated files in a local directory.

## Paired pilot, 14 December

General library built from clean source with Lean 4.33.1. The pinned export
matched `dbeb9610163d110a6276e6c9427cca69ca486f07fa0c5e806e313be6db9278dc`.
From repository root, with this toolchain and Python 3.13.13 available,
use a fresh local directory and run

```sh
set -eu
export LEAN_NUM_THREADS=1
q=research/work/Q120
d=$q/simplification
out=$(mktemp -d)
(cd formal && lake build Problem5.Work.Q120Parts Problem5.Work.Q120NamesSource \
    Problem5.Work.Q120Padding Problem5.Work.Q120Hints &&
  lake env lean --run "../$q/export.lean" > "$out/export")
nice -n 14 python3.13 -Bu "$d/bench.py" "$out/export" "$out/base" 123 226
nice -n 14 python3.13 -Bu "$d/stream.py" "$out/export" "$out/paired" 123 226
```

Matched blocks 0123 and 0226 contain W and V. All four baseline modules,
the two new helpers and both paired modules compiled with warnings as
errors and passed leanchecker. Apple M1 Max, 10 cores, 32 GiB, macOS
arm64, one Lean thread per process. The last part overlapped another
profile. Times are individual process wall times summed in seconds.

| Replay | Modules | Source bytes | Object bytes | Compile | Kernel | Max RSS bytes |
|---|---:|---:|---:|---:|---:|---:|
| Original blocks | 4 | 1181407 | 44063784 | 49.87 | 34.64 | 2098970624 |
| Paired blocks | 2 | 103207 | 18638064 | 30.43 | 28.60 | 1861877760 |
| New shared helpers | 2 | 4599 | 595552 | 2.99 | 3.58 | 1406337024 |

Pilot only. The certificate proposer tries fewer generalizations among
the same strict typing choices. The data elaborator emits constructors.
The paired traversal uses the original verified predicate. A preliminary
read of a still-growing export was correctly rejected by the input hash.
The successful profile started after export completion. Next compare
open-body inference and a reduced uniform test on identical blocks,
then check controls, all joins, final declarations and independent review.
