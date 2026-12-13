# Restricted size-16 source exclusions

On 13 December 2026, starting at b5139b440320e6ab1da8b9aaefb2681f2b3dbc26,
use the signed graph only to propose a contradiction on each subject.
Reuse the Q112 proof generator. Check every raw exclusion in Lean.
Compare each batch with its separate list of syntax trees by definitional
equality. Prove list length, exact order and exclusion for every member
by joining the batches. This obligation is separate from proving that
the restricted search covers all candidates.

[Claim](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7675055998).
The input is the restricted C167 export in its original order. The
[replay](replay.py) takes its 26,995 distinct negative subjects.
Compact each JSON term with no spaces and one trailing newline per
subject. The resulting SHA-256 is
`5b08d88dcee0564ce0c6f44277fcb68b144c02742b2544b0dd6f275712f30841`.
The digest covers the terms. It does not check the graph metadata,
the positive list or the coverage of the search.

The same C160 generator expands each cycle into a proof about
positive-recursive typing. Of 64 batches, the first 63 have 422
subjects each and the last has 409. The aggregate concatenates them
in order and proves both equality with the separate exported term
lists and exclusion for every member. A wrong cycle can make generation
or a proof fail. It cannot substitute for a Lean derivation.

## Reproduction

Use Python 3.12 and the pinned Lean 4.33.1. Reuse the C167 export when
available and give the replay a fresh directory outside the project.

```sh
work=$(mktemp -d)
python3.12 -B research/work/Q110/sixteen/restricted.py 16 --show-terms > "$work/size16"
nice -n 13 python3.12 -B research/work/Q110/negative-sixteen/replay.py "$work/size16" "$work/negative"
```

Replay runs one batch at a time and requires both compilation and
leanchecker. A process timeout is unknown. The output directory keeps
the module sources, compiled objects and axiom log for use by the
separate coverage proof. The receipt is written only after all checks.

## Result

All 64 parts and the aggregate passed compilation and independent
kernel replay. The Q112 graph dependency also passed. The seven
axiom checks matched. Only propext and Quot.sound occur in
`negativeIn_mem`. The other six use these two and Classical.choice.
[Review](../../../../reviews/q110-negative-sixteen.md).

This finishes the source exclusions for the table. It does not imply
that the listed terms lack target typings. The remaining size-16
question is whether every least separator would reach an earlier
typing test or one of the exact tables.
