# Checking all 16-node candidates for minimality

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7675174287).
Base 0f12210 combines b5139b4 and the Q118 coverage helpers at 18df9ed.

For every least closed separator, remove the maximal lambda prefix.
There must be an application. Traverse its shape with a continuation.
In either application child, stop the head restriction on crossing a
lambda. Check the duplication count of a lambda operator before trying
its arguments. Exclude a leading parameter applied to a projection even
inside the local lambdas. For every assignment that survives, use the
three redex cuts, the two existing typing tests or exact table membership.
Before assigning indices, use the Q118 depth theorem on the entire shape.

The finite checks must be kernel decisions for every first application
split. A failure or interrupted replay is unknown. The two tables must
match in Lean. Neither the Python scan nor a hash proves coverage.
The independent Q118 result is needed for an interval improvement.

## Replay

The helpers use the actual C165 and C166 predicates at every depth.
In a function position before a local binder, a variable is excluded.
At a lambda operator the paired argument must be a nonvariable and the
operator must use its binder at least twice. Below a lambda the only
index restriction in the filling procedure is the C165 projection rule.
A separate pass on complete subjects tests the C167 redex cuts. The
remaining alternatives are the same two typing tests used for size 15
and equality with an indexed subject. No arithmetic key by itself can
make a successful lookup.

The negative and positive lists have the C169 and C168 hashes.
Q110IndexSixteenExact compares both lookup trees with the actual
certificate subjects in order. The positive side uses the ordered
manifest, including all eight direct derivations. If any required
entry were missing, its index could not supply coverage. The replay
also checks the two endpoints of each table with and without that
table. These controls alone cannot establish completeness.

Run from the repository root using the pinned Lean 4.33.1 and Python
3.12. Reuse the [size-15 outputs](../../Q118/coverage/attempt.md),
the [restricted scan](../sixteen/attempt.md), the
[target replay](../strict-sixteen/attempt.md) and the
[source replay](../negative-sixteen/attempt.md). The variables below
specify their existing output paths. The fresh output uses symlinks
to those checked modules, so keep the original directories available.

```sh
python3.12 -B research/work/Q110/coverage-sixteen/replay16.py \
  "$size16" "$coverage15" "$target16" "$negative16" "$work/coverage16"
```

## Earlier verification checkpoint

The two helper modules passed kernel replay. Exhaustion and chunk
joining use propext, Classical.choice and Quot.sound. The conversion
of a full chunk uses only propext. All eight index parts, their join
and the exact equalities with C168 and C169 passed kernel replay.
The original temporary shell loop dropped the leading zero on row
09. No such unpadded file exists. The loop resumed at 09 without
replacing any completed result. The Python replay formats all names
with two digits. Digest checks and omission controls were added
after index generation. All previously generated modules compared
byte for byte with those emitted by the updated generator.

Rows 13 through 04 passed compilation and kernel replay. Rows 03
through 00, endpoint controls, the combined theorem, the size-15
lower bound and the full audit were pending at this checkpoint. The completed replay is recorded below.

## Small operands

For the last three rows, with at most two leading lambdas, the
two-node operator has only one variable leaf. At three nodes a
variable in operator position already fails the head condition.
This leaves a double lambda with a single variable. In both cases
duplication is impossible whatever the argument. With no prefix,
a bare variable argument is out of scope. Q110SixteenBoundary
proves these statements for an arbitrary fallback test. Both
theorems passed kernel replay with only propext and Quot.sound.
Only the three unstarted rows changed. All other generated files
matched byte for byte. Each row still requires all 15 splits.

## Completed replay

Using the proof sources at 93fc398, all fourteen prefix rows and all fifteen operator sizes per
row had passed kernel replay. Row 02 was interrupted during compilation
before it produced an object. It was rebuilt and replayed from its
unchanged source. The endpoint controls, table equalities and combined
theorem also passed. The 27 generated or copied Lean sources matched
the reference sources byte for byte. Feeding each filename, one zero
byte and the file contents into SHA-256 in filename order gives
`656d0fbd52f37b980bb07190eadfedb28981e7e92820c564083e6576afec907a`.

A reproduction check found that direct leanchecker invocation did
not discover a symlinked aggregate as its named target. Lean had
imported the files successfully. The runner now copies just the
three aggregates and links the large dependencies. With those copies,
both helpers, the boundary module, all three earlier aggregates,
index equality, omission controls and final theorem passed kernel
replay again. The axiom report was byte-identical. The original
row proofs were retained. This was a staged clean replay, with no
second run of the full set of rows.

All fifteen axiom sets matched. The C168 partition and count
equalities are axiom-free. The final five statements use only
propext, Classical.choice and Quot.sound. In particular
`seventeenNodeLowerBound` needs only closure, positive typability
and absence of an unrestricted Fω typing of that term.
`targetThroughSixteen` gives the direct implication at all smaller
sizes. `minimumBounds` includes the existing upper bound and
attainment of the least size. See [C176](../../../claims/C176.md).
The next size requires separate coverage of the [size-17 tables](../../../claims/C175.md).
