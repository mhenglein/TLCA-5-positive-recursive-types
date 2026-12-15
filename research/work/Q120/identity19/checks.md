# Q120 identity seed verification · 15 December 2026

- Base [d137379](https://github.com/mhenglein/TLCA-5-positive-recursive-types/commit/d13737909adb273540cc9b12f9b9d369b640aaba).
  Proof [0e59e5c](https://github.com/mhenglein/TLCA-5-positive-recursive-types/commit/0e59e5c5eff4ca554ca65ac77da4dd83bd986215).
- [Reproduction command and argument](README.md) · [Final theorems](Result.lean).
  Lean 4.33.1 arm64 Darwin, toolchain commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5,
  `LEAN_NUM_THREADS=1`. Deterministic enumeration with no random seed.
- **PASS** on the full literal comparison with `termsAt 0 11` and C182.
  SHA-256 of the concatenated 31,092 argument words, with no separator,
  `3b754ca246c494dd6e599b136de50b7dc6302064846417a92944a0e2ce8ddbdb`.
  The shape traversal retained all 2,188 shapes, including the 1,102
  with no closed filling. The 142 batches contained 21,800 cycle hints,
  9,103 strict typings, 151 unary typings and 38 reserved arguments.
  These are measured counts. The formal result uses the coverage
  implication, independent of the counts.
- **PASS** on all 19 off-tree modules compiled with warnings as errors
  and checked separately by leanchecker. Two existing stream helpers,
  Scope, Reserved, twelve groups, Coverage, Rows and Result.
  SHA-256 over sorted filenames, each followed by a zero byte and its
  exact source, is
  `97f666be5a96eea0c62720817e7226848f9025301eaa57645ed280674ccd14cd`.
  Verification proceeded in stages. The generated source and object
  hashes were matched before reusing any checked groups. Compare.lean
  runs as a separate test outside this digest.
- **PASS** on four rejection controls in Result.lean and all 38
  Fω scripts including whole-term erasure. No unresolved cases.
- **PASS** on `leanchecker --fresh -v Problem5.Work.Result`, replaying
  the combined proof and all its imports in an empty kernel environment.
- **PASS** on a clean checkout of the proof revision via
  `python3 -B scripts/reproduce.py --output "$out/repro"` for 65
  infrastructure tests and all six registered experiments. Lean was
  checked separately as above.
- **PASS** on these axiom sets in the
  [Problem5.Work.Q120Identity19 namespace](Result.lean#L5).

| Declarations | Dependencies |
|---|---|
| size, closed, exactShapes | None |
| combine | propext |
| control, finish | propext, Quot.sound |
| batch, covered, reservedTyped, noSeparator, named, atNineteen | propext, Classical.choice, Quot.sound |

## Independent review

An independent read-only AI reviewer checked the literal syntax,
quantifiers, coverage argument, use of imported theorems, all 38
reserved scripts, and kernel receipts. The reviewer also independently
derived typings for rows 20 and 25, using a polymorphic constant
function where the proof fixes a single input type. No proof or
coverage defect was found. This was an internal review.

The reviewer flagged two apparent index limits. The proposer's
36-entry array indexes graph vertices, whose largest measured label
is 34. The [decoder](../simplification/Q120Data.lean) reads the start
vertex in decimal. Letters encode equation positions, whose maximum
index here is 14. I checked both maxima on all 31,092 subjects.
A 26-entry vertex array would be too small.

The original 18-node classification benchmark and the unrelated full
library audit were outside this targeted check. The generated modules
stay outside the default library and CI. The C186 deduction in the
[research note](README.md) relies on the existing classification.
