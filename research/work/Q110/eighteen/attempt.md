# A size-18 search using necessary conditions before typing

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7685129968)
at e91ab04. Generate the two children of the first application by
size after stripping k leading lambdas. At the surface require the
duplicating operator and variable-argument conditions. Below it use
the local binder depth, reject repeated-head conflicts, removable
redexes and calls to prefix parameters that fail local demand. Apply
the projection and erasure restrictions at all redexes. Only then
run the two typing tests. Compare with independently filtering the
existing size-17 subjects. Check the new lists for closure, size,
duplicates, odd walks and strict target search misses. Include both
the 18-node control and 20-node witness as direct tests of the filters.

This is a computation. Neither enumeration nor a search miss proves
a bound. An interrupted run remains unknown.

## Result

The 17-node comparison recovered exactly the same mapping from
retained terms to graph verdicts as the C175 export after the extra
restrictions. All 56 strict misses match the earlier unary list.
At 18 the two searches left 25 terms. The fifth in the recorded
order is the witness studied in the [direct proof](../residual18/attempt.md).
The 22nd is the known [18-node control](../double/attempt.md).
Search misses therefore include terms with different typing behaviour.

| Stage | 17 | 18 |
| --- | ---: | ---: |
| Reaching the term tests | 761,728 | 3,648,156 |
| First test | 722,333 | 3,447,884 |
| Ordinary test | 10,272 | 54,491 |
| Residuals | 29,123 | 145,781 |
| Odd walks | 22,619 | 114,796 |
| Graph passes | 6,504 | 30,985 |
| Strict search misses among graph passes | 56 | 286 |
| Unary trees among misses | 56 | 261 |
| Remaining subjects | 0 | 25 |

These counts describe the computation only. In particular, no claim
of exact size-18 coverage or kernel checking of these new tables is
needed for the minimum. The [review](../../../../reviews/q110-eighteen.md)
describes the independent checks and their limits.

## Reproduction

Use Lean 4.33.1 and Python 3.12. The input is the [size-17 export](../seventeen/attempt.md).
Set scan to its directory. From the project root use a fresh directory.

```sh
out=$(mktemp -d)
dir=research/work/Q110/eighteen
(
  cd formal || exit 1
  export LEAN_NUM_THREADS=1
  ulimit -t 600
  nice -n 16 lake build Problem5.Work.Q110Erased Problem5.Work.Q110OrdinaryEleven || exit 1
  for n in 17 18; do
    nice -n 16 lake env lean --run "../$dir/scan.lean" "$n" >"$out/raw$n" || exit 1
  done
) &&
nice -n 15 python3.12 -B "$dir/residuals.py" "$scan/size17.jsonl" "$out" &&
python3.12 -B "$dir/unary.py" "$out" >"$out/result" &&
tail -n +2 "$out/result" | cmp - research/work/Q110/residual18/subjects.jsonl
```

The ordered SHA-256 of compact JSON pairs [verdict,term] with one
final newline per pair is
`6a8ef89253c5dd5afb72e85d28c07813fce44dbf6925c20d9d1d4a32ab9a5d0f` at
17 and `39acc131f605397bbdd23fcf497be3b1ad2d8aa197b8ac3c50accff89c6c8dfb`
at 18. The Lean runs took about 26 and 117 seconds. Early setup
attempts hit an identifier collision in Lean and two Python import
collisions. The successful run used a distinct script name and
checked the C175 digest directly.
