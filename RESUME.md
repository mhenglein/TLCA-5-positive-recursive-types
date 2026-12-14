# TLCA 5 · Research checkpoint

14 December 2026 · [Research issue](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/125)

[Main at capture](https://github.com/mhenglein/TLCA-5-positive-recursive-types/tree/ec89762cbfdedf8d7b6cfe7023f94249232a8ec3) is the published baseline and supersedes earlier drafts for results already there. Keep this file off main.

## Verification and limits

The published minimum and both 18-node separators remain unchanged. The smaller 120-module source compiled. Nine declarations were read back. Full replay was still pending at this checkpoint and the repeat of the baseline was stopped.

This snapshot includes work through `3f0ce9a8a1e3ccdc55c861cf20e15276446d1ad1` with 0 additional selected working files. Integration checks covered file integrity and scope. The full provisional tree has not been certified.

## Next test

Use research/work/Q120/simplification/RESUME.md to finish the per-module replay and verify hashes and exact dependencies. Do not infer a timing advantage from compilation or the partial repeat.

Recheck ownership and the current default branch before resuming. Preserve later changes and keep source claims distinct from checked results.

## Files changed from the baseline

- `research/work/Q120/simplification/.gitignore`
- `research/work/Q120/simplification/Q120Controls.lean`
- `research/work/Q120/simplification/Q120Data.lean`
- `research/work/Q120/simplification/Q120Stream.lean`
- `research/work/Q120/simplification/RESUME.md`
- `research/work/Q120/simplification/bench.py`
- `research/work/Q120/simplification/compare_runs.py`
- `research/work/Q120/simplification/controls.py`
- `research/work/Q120/simplification/review.md`
- `research/work/Q120/simplification/stream.py`
- `research/work/Q120/simplification/tailcheck.py`
- `research/work/Q120/simplification/verify.py`
