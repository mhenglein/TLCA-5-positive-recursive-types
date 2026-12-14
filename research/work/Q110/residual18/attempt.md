# The 25 remaining terms at size 18

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7685227907)
at e91ab04. Match these subjects to the last stage of the size-18
experiment. Try direct unrestricted typings of the original syntax.
For the repeated application cases, type one callback at a single
polymorphic declaration with an instance at each step. Try endpoint
types parametrized by a constructor that moves a leading arrow between
two consecutive instances. Test the 18-node control separately.
For cases with no identity seed, choose the seed type from the first
instance. Use a pointwise list theorem, closure and size checks. No
failure of proof search entails a separation. No claim of coverage.

## Candidate 5

[Expanded scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7685268603).
Instead of seeking more typings, test separation of the fifth term.
Keep the origin of y from the first call as in C182. This time the
seed is a variable. For a fixed generic input length s, the argument
λz.y forces the length v of y below s. If v can grow by specializing
the declaration, the generic call y (...) must consume one of v.
If it cannot grow, the output cannot be the next input. A terminal
head bound by the prefix of g gives the earlier rigid contradiction.

## Outcome

Subject 5 separates. The original plan to type all 25 is therefore
false. The [search](../eighteen/attempt.md) produced the
[ordered subjects](subjects.jsonl) with SHA-256
`28e7296972df732d586e5bb5a6521ea4f5ad1c1c23985ac98da9269322619a29`.
Subject 22 is the already checked two-typing control from C182. We
leave the other 23 unclassified here. Their status is immaterial to
minimality. The proof uses no size-18 table or search assumption.

[Ordinary proof](../../../claims/C183.md) ·
[Lean witness](../../../../formal/Problem5/Work/Q110Minimum.lean) ·
[Exact minimum](Q110ExactMinimum.lean) ·
[Review](../../../../reviews/q110-residual18.md)

## Reproduction

Use Lean 4.33.1. From a clean checkout, run the following for the
witness alone. This step requires no finite tables.

```sh
cd formal
export LEAN_NUM_THREADS=1
lake build Problem5.Work.Q110Minimum
lake env leanchecker Problem5.Work.Q110Minimum
lake env lean --stdin <<'LEAN'
import Problem5.Work.Q110Minimum
open Problem5.Work.Q110Minimum
#check positive
#check separatorAt18
#print axioms size
#print axioms positive
#print axioms closed
#print axioms link
#print axioms coreImpossible
#print axioms noOmega
#print axioms separatorAt18
LEAN
```

For the minimum, use the completed [C180 replay](../coverage-seventeen/attempt.md)
with its original inputs still available. Set seventeen to the output
directory of that run, and out to a new path outside the checkout.
From the repository root run

```sh
nice -n 15 python3.12 -B research/work/Q110/residual18/replay.py "$seventeen" "$out"
```

This is a separate proof. It verifies the manifest of the 65 C180
sources and the earlier audit. It copies that replay environment,
recompiles the size-17 conclusion, the new witness proof and the exact
minimum, runs leanchecker on each, and checks all 31 axiom sets.
The earlier checked objects must come from the cited replay. A source
manifest alone cannot authenticate arbitrary compiled objects.

The clean build of the witness at 9180455 passed all 120 jobs and
kernel replay. Size requires no axioms, positive typing uses propext,
and closure adds Classical.choice. The origin lemma, core exclusion
and target exclusion use propext and Quot.sound. The separator theorem
and both minimum theorems use propext, Classical.choice and Quot.sound.

An initial test directory contained extra pilot sources. The manifest
check rejected it before proof compilation. The clean 65-source C180
environment with the same 64 intermediate objects passed. Both the
development run and a clean archive of 30e9dfb returned identical
statement and axiom reports. No inference tables were regenerated.
