# Smaller kernel replay for both least separators

[Issue #125](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/125)
· [Original replay](../kernel.md) · [Public theorems](../Q120Complete.lean)
· [Independent review](review.md)

## Verified result

**PASS on 14 December 2026.** The complete smaller proof establishes the
same unconditional minimum of 18 nodes and exactly the two α-classes
represented by W and V. All 120 modules compiled and passed leanchecker.
Generated Lean source shrank 91.93%. On the 41 matched blocks, compilation
and kernel checking used 46.50% less CPU time. A complete matched timing
of the old proof remains open.

The streamlined replay uses the same public statement, coverage proof and
axiom audit as the original. [Run it from a clean checkout](#reproduction)
or [compare the measured costs](#matched-partial-comparisons).

The [verified revision](https://github.com/mhenglein/TLCA-5-positive-recursive-types/commit/a830f5b77ee6c2dac17130bc99a3c67b05e16224) was based on
`652b09a54974336dbb0dd7d82d5602b94724a01b`. The paired pilot is
`5b74b80e7d710a7caf1ad80667525747b6c09252`. The proof and generators
are pinned by `62b42290db89e660055fcbdd6eefe16c40177b8c`. Review and
receipt checks followed in `ce314dc5e98f8fac4c0088ed87fe76d31c11848b`
and `3f0ce9a8a1e3ccdc55c861cf20e15276446d1ad1`.
The fixed comparison sample is in `dc7bac5c31e12635eae73190a42d9921209da4f3`.
The original proof,
both witnesses, the shared library and the registries are untouched.

## Argument

[Q120Stream](Q120Stream.lean) assigns bottom to all k leading variables
at once. If finite inference succeeds on the open body, `inferSound`
and `closeBottom` type the identical closed term in Fω. This rules out that
term as a separator without inferring the type of each outer lambda.
Omitting the depth test cannot lose a shape that failed all the old tests.
For each separator, membership in the old residual list implies membership
in the new one. This restricted implication suffices for `Q120Kernel.Done`.
The proof requires neither completeness of inference nor leastness after
padding.

Each batch consumes exactly one hint per generated residual. Induction
on the term list reduces the head case to `Q120Hints.solve`. A missing
or extra hint fails. No literal residual list is printed. [stream.py](stream.py)
tries fewer generalizations for strict typings and searches for an odd walk
before merging every arrow pair. [Q120Data](Q120Data.lean) elaborates
prefix codes into ordinary constructor expressions. Marking those data
definitions noncomputable avoids code generation. Lean still checks the
terms, hint applications, legal merges, parity and all split equalities
by kernel reduction.

The original join checks 393 pieces across 176 splits, including empty
cases. Combining dependent proofs uses the original padding and named
transfer theorems. The last source is byte-identical to Q120Complete.lean,
SHA-256 `33e2c2b63ced9491bd70ca42f117a02f5741a67cfdf4be23ff4a603ebb561d4e`.
The classification quantifies over one arbitrary raw term. It says that
closedness, 18 nodes, positive typability and failure of every Fω typing
are together equivalent to literal equality with W or V. No computed
result or bound is a premise.

## Full run

Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
Lake 5.0.0, Python 3.13.13, arm64 macOS, Apple M1 Max, 10 cores and
32 GiB. Each Lean process used one thread. The machine was shared and
load varied. Peak RSS is the maximum for one process, including shared
mappings. CPU times sum user and system time from macOS /usr/bin/time.

| Proof sources | Original | Stream |
|---|---:|---:|
| Modules | 754 | 120 |
| Bytes | 116,817,977 | 9,423,720 |
| Kernel decisions | 6,041 | 4,368 |

Both source sets were regenerated on the same export. The stream count
includes the two helpers, 99 batches, 17 joins, rows and conclusion. The
source reduction is 91.93%. Counted bytes exclude shared imports,
proposers, controls, timing scripts and commentary. Hash each file name
including .lean, a zero byte and the source bytes in plan order.
The cumulative digests are
`604081c69b20a538fd53d941079a5e5d987c5a1dfe57d7a2850f16972d400f4f`
and `9f41aa182e296ad116fe8f52d787b2c64f145647b1fb94fd232d6d6754bc8f01`
respectively.

| Fresh stream run | Wall seconds | CPU seconds | Sum of process elapsed seconds | Peak RSS bytes |
|---|---:|---:|---:|---:|
| Compile | 2,010.576 | 4,386.28 | 7,844.388 | 5,393,481,728 |
| Kernel | 2,069.761 | 4,447.17 | 12,053.394 | 5,408,817,152 |
| Combined | 4,080.337 | 8,833.45 | 19,897.782 | 5,408,817,152 |

Four workers compiled the modules with warnings as errors. During
leanchecker replay two more workers joined the four primary workers.
Once all checks were assigned, I interrupted the primary Python dispatcher
to prevent duplicate work. Its exit code was 130. The active Lean
processes finished normally. The [combined audit](tailcheck.py) passed
with 55 primary and 65 supplementary successes, no overlaps and no gaps.
The worker count of four in the driver header describes its own pool.
An independent reader checked all 240 logs and their receipts.

The clean timings cover the fresh proof tree after the common library
build and proposal generation (58.623 s for stream preparation). They
exclude controls, final axiom readback and post-run hashes. Wall times include scheduling and receipt
writes. Parallel tasks overlap. There are 72,527,208 bytes of stream
objects. All 160 common project objects matched byte for byte between
the clean library and the two timed trees.

The original source digest matches the published run. Contention
threatened the verification deadline, so I stopped scheduling the old
proof and let the active jobs finish. All 345 generation modules and
75 certificate modules compiled.
The published serial timing and the new parallel run are not a controlled
comparison. No full-run percentage speedup or 75% result is claimed.

## Matched partial comparisons

[matched.py](matched.py) fixes the original block IDs before measuring
the old kernel checks. These are all 33 complete stream batches for
which both original modules per block had compiled. They cover 41 of
345 blocks, 14,257 shapes, an estimated 180,275 assignments and 76,977
of 188,635 residual terms (40.81%). Both one-time stream helpers count.
Joins and final statements are excluded on both sides. All 82 original
and 35 stream modules compiled and passed leanchecker. Neither witness
is in this sample. Both are in the separate pilot and full replay.

| Matched inputs | Original | Stream | Reduction |
|---|---:|---:|---:|
| Source bytes | 44,799,753 | 3,171,986 | 92.92% |
| Object bytes | 1,242,310,632 | 21,562,424 | 98.26% |
| Compile CPU seconds | 1,876.37 | 795.84 | 57.59% |
| Kernel CPU seconds | 1,151.15 | 823.88 | 28.43% |
| Combined CPU seconds | 3,027.52 | 1,619.72 | 46.50% |
| Combined retired instructions | 16,682,469,529,066 | 8,398,182,341,724 | 49.66% |
| Sum of process elapsed seconds | 5,758.819 | 3,453.000 | 40.04% |

Selection by availability favours large certificates. Both compilations
used four workers. The old kernel sample used two workers and the new
sample comes from the full replay with up to six. CPU sums include all
user and system time for the selected processes. Summed elapsed times
include waiting under different loads. Neither metric measures the
wall time of an isolated matched run. Do not extrapolate to all blocks.

An earlier six-block pilot included 0007, 0080, 0123, 0222, 0226 and
0256. They include W, V, an empty residual stream, a generation-heavy
block and the largest certificate count. The original 12 modules took
141.38 s compiling and 97.49 s in leanchecker. Six new modules plus the
two one-time helpers took 75.08 s and 73.72 s, a 37.7% reduction in
summed process elapsed time. This pilot predates removal of one unused
helper theorem. The initial paired version on 0123 and 0226 took
30.43 + 28.60 s versus 49.87 + 34.64 s, excluding 6.57 s for shared
helpers. The later open-body version reduced the paired cost on 0123
from 31.71 to 29.93 s. On 0080 the structural pilot took 21.62 s
against 36.93 s originally. The early graph walk on 0256 gave 55.24 s
against 100.14 s originally. Concurrent load varied between trials.
An early read of a still-growing export was rejected by its digest.
Only the complete export was used for measurements.

## Reproduction

The default full classification check runs the smaller proof. Start in a clean checkout with the pinned toolchain and run from the repository root.

```sh
python3 -Bu scripts/check_q120.py
```

The command runs the audit, controls, export, compilation, kernel replay and final axiom checks. It prints a fresh output directory. Keep `stream/report.json` and `stream/axioms.log` there as evidence. Use `--out PATH` to select a new directory or `--jobs 1` to reduce peak memory. A full run can take over an hour.

For the original serial check, run `python3 -Bu scripts/check_q120.py --original`. It uses the [original runner](../kernel.md#reproduction) and writes its own results under `original/`. The two paths share the audit, export and theorem statement. Each generates and checks its own proof.

### Individual steps and timing comparisons

Start in a clean checkout with no previous formal/.lake build and the
pinned programs on PATH. Run from the repository root. Each timed
process has a 1,800-second limit. The comparison scripts below use the
macOS timing fields and file creation times. Keep the temporary
directory outside the checkout.
A complete ordinary stream verification needs no second pool or old run.

```sh
set -eu
export LEAN_NUM_THREADS=1
q=research/work/Q120
d=$q/simplification
out=$(mktemp -d)
nice -n 16 python3.13 -Bu "$q/audit.py"
nice -n 16 python3.13 -Bu "$d/controls.py" "$out/controls"
(cd formal && nice -n 16 lake env lean --run "../$q/export.lean" > "$out/export")
nice -n 16 python3.13 -Bu "$d/verify.py" stream "$out/export" "$out/new" --jobs 4 > "$out/new.log"
cat "$out/new/report.json" "$out/new/axioms.log"
```

The export SHA-256 is
`dbeb9610163d110a6276e6c9427cca69ca486f07fa0c5e806e313be6db9278dc`.
The proposed 188,635 hints comprise 108,473 negative, 79,876 strict,
261 unary and 25 direct. A diagnostic substituting the new residual
function returned a byte-identical export. The 944,608 assignment
estimate still uses the original uniform test. It is not a counter of
the new traversal.

```sh
sed -e 's/^import Problem5.Work.Q120Parts/import Problem5.Work.Q120Stream/' \
    -e 's/let ts := remaining k s/let ts := Q120Stream.residual k s/' \
    "$q/export.lean" > "$out/alt.lean"
(cd formal && LEAN_PATH="$out/controls/lib" lean --run "$out/alt.lean" > "$out/alt-export")
cmp "$out/export" "$out/alt-export"
```

For an optional full matched comparison on a quiet machine, use the same
library, export, worker count and fresh directories.

```sh
nice -n 16 python3.13 -Bu "$d/verify.py" baseline "$out/export" "$out/old" --jobs 4
python3.13 -Bu "$d/compare_runs.py" "$out/old" "$out/new"
python3.13 -Bu "$d/matched.py" report "$out/export" "$out/old" "$out/old" "$out/new"
```

For the recorded run, two additional workers took unstarted kernel
checks from the other end of the queue in the same fresh tree. The
first command below runs concurrently after compilation. The report
requires a successful check of every module, verifies source and
object digests and all common imports, and audits the final declarations
again. It uses the first successful check per module, timing from the
first macOS log creation to the last required receipt. The smaller
baseline sample likewise uses its original compiled objects.

```sh
nice -n 16 python3.13 -Bu "$d/tailcheck.py" "$out/new" "$out/tail" 2
python3.13 -Bu "$d/tailcheck.py" report "$out/new" "$out/tail" "$out/new.log"
nice -n 16 python3.13 -Bu "$d/matched.py" "$out/old" "$out/slice" 2
python3.13 -Bu "$d/matched.py" report "$out/export" "$out/old" "$out/slice" "$out/new" "$out/tail"
```

## Checks and limits

* PASS [general audit](../audit.py) on 16 Q120 modules, 42 declaration
  checks and the original controls. PASS [additional controls](Q120Controls.lean)
  on both witnesses, their independent 46- and 15-term families, missing
  and surplus hints, wrong erasure, bad merges, walk parity, omitted cases
  and malformed input codes. Both new checker theorems use precisely
  `propext`, `Classical.choice` and `Quot.sound`.
* PASS final statement and axiom readback before and after the full
  kernel replay. The two logs were byte-identical, SHA-256
  `5aaeff485170fc77d274ab9aadfbac5b6f529183f73b4e03b1cd174e78b737d9`.
  `Q120Rows.rows` and seven declarations of `Q120Complete` use precisely
  those three axioms. These are `exhaustive`, `minimum`, `classification`,
  `named`, `least`, `two` and `profile`.
  `Q120Complete.common` uses none. No new axiom, proof hole or unchecked
  native decision is required.
* PASS fresh-checkout infrastructure and E001–E006 at both `62b4229`
  and `3f0ce9a` via `python3.13 -Bu scripts/reproduce.py --output` with
  a fresh external destination. The optional formal smoke test in that
  script was NOT RUN. The Q120 checks above were run separately.
* Full old timing INCOMPLETE. The ordinary two-run comparison is the
  next test. Keep the generated trees, profiles and receipts local.
  [Issue #125](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/125)
  records the final branch tip, combined-tree checks and handoff.
