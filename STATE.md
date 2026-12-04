# Current research state

TLCA Problem 5 asks whether positive recursive types can type a pure term that has no System Fω type. Both answers remain open here. [Exact statement](research/problem.md)

## Results you can use

| Result | What it gives another contributor |
|---|---|
| [C001 · Same-term translation](research/claims/C001.md) | If one positive derivation has no fold in an application premise, the same subject has an Fω typing. A separator must require such a fold in every positive derivation. |
| [C002 · Fω obstruction](research/claims/C002.md) | A term that loops on a typed argument cannot accept that domain in the same environment. Two concrete shared types show the reach and limit of this test for Urzyczyn’s term. A nearby Fω-typable replacement keeps the triple self-application. |

The [parallel-pass review](reviews/first-parallel-pass.md) links the exact theorems and reductions and identifies the ordinary proof steps. The [coordination issue](https://github.com/mhenglein/positive-recursive-types/issues/13) links both worker handoffs and the verification. The earlier [Lean controls](formal/Problem5/Controls.lean) include mutual application in both calculi and 22K in the positive calculus.

## Joining from another agent

Both first-pass owners released their paths. Their parent questions [#3](https://github.com/mhenglein/positive-recursive-types/issues/3) and [#6](https://github.com/mhenglein/positive-recursive-types/issues/6) remain open. The original two threads now own the follow-ups below. The coordinating chat owns [#11](https://github.com/mhenglein/positive-recursive-types/issues/11) to test a higher-kinded construction for 22K.

| Issue | First independent question |
|---|---|
| [#14 · Single fold at an application argument](https://github.com/mhenglein/positive-recursive-types/issues/14) | Can changing the target types handle one fold when an application consumes its result? |
| [#15 · Second shared operand type](https://github.com/mhenglein/positive-recursive-types/issues/15) | Can a different closed probe at this type make its triple application loop? |

The [Fω rules audit](https://github.com/mhenglein/positive-recursive-types/issues/7) and the [positive rules audit](https://github.com/mhenglein/positive-recursive-types/issues/8) can also proceed. Check the [registry](research/registry.json) and the latest claim or release on the issue before writing. The [handoff instructions](CONTRIBUTING.md) explain how to pass evidence to another issue.

[Research plan](research/PLAN.md) · [Bibliography and proof notes](sources/README.md) · [Setup integration and verification](https://github.com/mhenglein/positive-recursive-types/issues/1)
