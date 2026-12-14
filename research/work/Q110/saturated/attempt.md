# Removing a shared projection when its binder is always applied

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7683054403).
Base e99a55b. Let I = λv.v and K = λv z.v. Consider any term
containing (λx.B) P where P is I or K. Require every occurrence of
the indicated x to be the immediate function in x U. Extra arguments
and nested calls are allowed.

Use the marker erasure test of Q036 to detect this condition under
binders. Contract the redex, then contract just the inserted projection
calls. Each x U leaves the shortened U for I, or λz.U with a fresh z
for K. Check that the size drops, positive typing is preserved by beta
reduction and the shortened target typing lifts at its exact result
type. Lift through arbitrary surrounding syntax, including binders.
Test nested, shadowing and bare occurrences. This would exclude these
redexes in every least closed separator. It does not assume a bound on
conflicting heads. C091 rules out lifting arbitrary types if there are
also bare occurrences. C093 has different graph hypotheses.

## Result

The [general proof](../../../../formal/Problem5/Work/Q110Saturated.lean)
at f035d04 handles I and K. It requires only a first argument to x,
including for K. Nested calls, extra arguments, open bodies and
arbitrary enclosing one-hole contexts are allowed. The bare-use test
tracks shadowing explicitly. The proof uses Q036's erasure certificate
for the pattern of occurrences. For K its erased term is only an
intermediate witness. The actual shortened term retains a fresh lambda
at each call. No result here concerns arbitrary projection arities.

Lean 4.33.1 built the new module from a clean source archive with
dependencies from the concurrent clean build of a29308f. All 55
dependency sources then available matched byte for byte. Kernel
replay passed. The shortening theorem and bare-test equivalence use
propext and Quot.sound. The two minimality consequences also use
Classical.choice. The controls are axiom-free.

From the repository root, with the C175 input already available, run

```sh
python3.12 -B research/work/Q110/saturated/measure.py "$scan/size17.jsonl"
python3.12 -B research/work/Q110/saturated/independent.py "$scan/size17.jsonl"
cd formal
export LEAN_NUM_THREADS=1
lake build Problem5.Work.Q110Saturated
lake env leanchecker Problem5.Work.Q110Saturated
lake env lean --stdin <<'LEAN'
import Problem5.Work.Q110Saturated
open Problem5.Work.Q110Saturated
#print axioms shorten
#print axioms necessary
#print axioms bareExact
#print axioms bareRequired
#print axioms controls
LEAN
```

## How often the restriction applies

On the two [C175 lists](../../../claims/C175.md), count each term once
even if it contains several qualifying sites. A second traversal kept
a stack of distinct binder records and marked every use in a value
position. It agreed with the direct recursive test on all four counts
and found no term with both kinds of site.

| List | I only | K only | Both | Neither |
| --- | ---: | ---: | ---: | ---: |
| 7,297 target typings | 125 | 34 | 0 | 7,138 |
| 27,206 source exclusions | 1,927 | 138 | 0 | 25,141 |

These are computational counts on 34,503 terms with ordered input
digest `3bbeb5b90de745e67137820cf2a8d06333d79d638e7c59a224d29f31d4aa559b`
in the C175 encoding. The 2,224 hits already have individual
certificates. They give no further numerical bound. A next question
is whether a common declaration can accommodate one bare occurrence
together with calls under additional hypotheses on their arguments.
