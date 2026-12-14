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

## Structural pilot and full-run checkpoint

The second algorithm assigns bottom to the k prefix variables at once.
Success of finite inference on the open body gives an actual Fω typing by
`inferSound` and `closeBottom`. For a separator this is impossible.
Dropping the depth test cannot lose a member of the old residual list on
a uniformly hard shape. The implication proved in `retained` needs
`IsAnswer`, exactly the hypothesis in `Done`. No leastness of a padded
term or completeness of inference is assumed. The resulting list is
checked in place by `fast`. The output still uses the original joins,
including empty pieces, and the entire original Q120Complete.lean.

The proposer may stop before all equations have been merged. It searches
the current multigraph for an odd walk and removes unused steps. Lean
rechecks every merge and walk with the original Q120Hints predicate.
Noncomputable data definitions avoid compiling code for literal lists.
The kernel still reduces the checks. Bundling changes imports and file
boundaries while keeping the proof namespaces and their order.

For the six pilot blocks 0007, 0080, 0123, 0222, 0226 and 0256, the original
12 modules used 3,017,720 bytes of source and 100,806,376 bytes of objects,
141.38 s compile and 97.49 s kernel. The six smaller modules used 235,269
and 1,748,440 bytes respectively, 72.06 s and 70.95 s. Max process RSS
fell from 3,070,918,656 to 1,843,675,136 bytes. These are matched partial
runs with variable concurrent load. The two shared helpers are extra.
The last cleanup removed an unused theorem from the shared helper.
The six blocks include generation-heavy 0080, certificate-heavy 0256,
an empty residual stream and both winning blocks. Kernel checks passed
on all of them and a test joining three complete splits. The new controls
passed, including missing, surplus, malformed, wrong merge and both
witness tests. The two checker theorems use exactly propext,
Classical.choice and Quot.sound.

The initial paired pilot above refers to commit
`5b74b80e7d710a7caf1ad80667525747b6c09252`. Use the following commands
for the full comparison after setting q, d, out and building and exporting
as above. Each output must be new. Jobs are single-threaded Lean processes.
The export, dependency library and toolchain must remain fixed throughout.

```sh
nice -n 16 python3.13 -Bu "$q/audit.py"
nice -n 16 python3.13 -Bu "$d/controls.py" "$out/controls"
nice -n 16 python3.13 -Bu "$d/verify.py" baseline "$out/export" "$out/old" --jobs 4
nice -n 16 python3.13 -Bu "$d/verify.py" stream "$out/export" "$out/new" --jobs 4
```

The two timed phases cover compilation from fresh generated sources and
leanchecker on every such object. The stream phases include both new
helpers. The general library, controls, export, proposal time, post-run
hash checks and final axiom readback are outside those phases. Report
both wall and summed process times. The maximum individual RSS includes
shared mappings. It is not a sum of simultaneous footprints.

Full runs and independent review still pending at this checkpoint. The
baseline started first from the matching 754-module source digest.
Next check the entire stream build and kernel replay, read back all nine
declarations, compare receipts, and update #125 before releasing ownership.

## Review and checks at 62b4229

[Independent review](review.md) found no blocking proof problem.
At `62b42290db89e660055fcbdd6eefe16c40177b8c` the fresh-clone
`python3.13 -Bu scripts/reproduce.py --output <fresh-external-directory>`
gate passed infrastructure and E001–E006. Its optional formal smoke test
was not run. The separate Q120 audit passed all 16 module checks, 42
axiom comparisons and its original Lean controls.

For a diagnostic with the new residual computation, after the controls
step, keep the original export's assignment estimates and change only
the source of the proposed terms. From repository root run

```sh
sed -e 's/^import Problem5.Work.Q120Parts/import Problem5.Work.Q120Stream/' \
    -e 's/let ts := remaining k s/let ts := Q120Stream.residual k s/' \
    "$q/export.lean" > "$out/alt.lean"
(cd formal && LEAN_PATH="$out/controls/lib" lean --run "$out/alt.lean" > "$out/alt-export")
cmp "$out/export" "$out/alt-export"
```

Both files had the pinned digest. This is evidence of matched proposals.
In particular 944,608 is the original assignment estimate. The proof
only needs the retention implication. The new proposal stream has
108,473 negative, 79,876 strict, 261 unary and 25 direct hints.

The two fresh proof trees are running at this checkpoint. Both use
the same 160 shared project objects. The baseline reproduces the
published cumulative SHA-256. The stream tree has 120 modules including
the two new helpers, 9,423,720 source bytes and 4,368 kernel decisions,
with cumulative SHA-256
`9f41aa182e296ad116fe8f52d787b2c64f145647b1fb94fd232d6d6754bc8f01`.
Its Q120Complete.lean matches byte for byte. These are source counts
until the build and replay pass. The two runs overlap on a shared host.
Compare process CPU time and instructions as well as elapsed time.
Phase wall times include within-phase scheduling and receipt writes.

Next require both final reports and run
`python3.13 -Bu "$d/compare_runs.py" "$out/old" "$out/new"`.
It checks both readbacks, the 160 dependencies, every source and object
digest and the totals. Keep all build and timing logs local.

## Clean compilation and readback

All 120 stream modules compiled with warnings as errors from the fresh
tree in 2,010.576 s wall (four workers). The 72,527,208 bytes of objects
exclude the common library. The nine final declarations and exact axiom
lists passed an initial readback. The complete kernel replay remains
pending at this checkpoint.

The timed repeat of the old proof stopped voluntarily after all 345
generation modules and 75 certificate modules compiled. Increasing
contention threatened completion of the new replay before the deadline.
The 420 old modules are a partial build only. No complete run-to-run
speedup can be inferred from it. The old source hash and the six matched
pilots remain available. The original library and both fresh trees had
160 identical common objects by a byte comparison.

For a normal reproduction run the stream command above to completion.
On this host the main kernel pool started with four workers. Two more
single-threaded workers took unstarted modules in reverse order using
[tailcheck.py](tailcheck.py) on the same untouched library. Separate
logs are kept. The optional commands below use the stream command's
stdout saved as `$out/new.log`. Start the first while the kernel phase
is in progress and run the second only after all modules pass.

```sh
nice -n 16 python3.13 -Bu "$d/tailcheck.py" "$out/new" "$out/tail" 2
python3.13 -Bu "$d/tailcheck.py" report "$out/new" "$out/tail" "$out/new.log"
```

The report uses each module's first successful check once. It requires
all original source and object hashes, the pinned cumulative source
digest and the 160 common imports. It measures elapsed kernel time
from creation of the first time log on macOS to the last required
receipt, and re-reads declarations and axioms. The two-run comparison
command in the previous checkpoint applies to two completed ordinary
runs. No checks are accepted from earlier pilots.

## Larger matched comparison in progress

The interrupted build supplies complete old generation and hint modules
for all original blocks in 33 of the new bundles. [matched.py](matched.py)
freezes those 41 block numbers before timing the old kernel checks.
Together they cover 14,257 shapes and 76,977 residuals. Selection is by
availability and favours large certificate batches. Both shared stream
helpers count in this comparison. Neither side includes joins.

```sh
nice -n 16 python3.13 -Bu "$d/matched.py" "$out/old" "$out/slice" 2
python3.13 -Bu "$d/matched.py" report "$out/export" "$out/old" "$out/slice" "$out/new" "$out/tail"
```

The full stream and this partial comparison both still need their
remaining kernel checks. The fresh-checkout infrastructure and six
experiments passed again at `3f0ce9a8a1e3ccdc55c861cf20e15276446d1ad1`.
Next read both reports, repeat the axiom audit, check the latest
combined tree and hand off the verified scope in #125.
