# Can one shared callback force two count choices at the same domain?

Q018, 2026-12-05. Base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`. Completed construction and obstruction. [Issue #20](https://github.com/mhenglein/positive-recursive-types/issues/20)

## Exact question

Can a closed positive client that calls one function on both Church booleans force two different counts at a single Fω input? The construction shares the count, the function lifting the two stream operations, and the callback that receives the two booleans. We test its literal target typing at arbitrary finite kinds.

## Terms and results

Write K=λr y.r, L=λr.r a, I=λr.r and D=λf k r.k (f (f r)). Write 0̄ and 1̄ for the literal Church numerals; T=K and F=0̄ are the two booleans. All applications below are part of the subject.

    J      = λn a x.(λd.n (d K) (n (d L) I) x) D
    Choose = λb.J (b 0̄ 1̄)
    Both   = λh.(λf.h (f T) (f F)) Choose.

* **Proved for every typing.** J m̄ reduces to λa x.x for every m. Even so, in a typing J:Θ→V, any two numerals p̄,l̄ at Θ satisfy 2+2|p−l|≤the normalized right-arrow spine of V. The reason is that a derivation for a shared variable may be replayed with two independent variables at the very same type. Substituting different counts then exposes the difference. This reasoning works in an arbitrary kind environment with proper Θ and V and empty term context.
* **Exact special case.** Set P=∀X:*.X→X and T₀=∀A:*.P→A→A. A set of numerals fits one closed input of J at output T₀ iff it has at most one member. The construction realizes every singleton. The identity and Church one can share the count-one input; the statement classifies numeral indices, not all inhabitants.
* **Ruled out as a separator.** No one selector input of Choose at output T₀ admits both booleans. Nevertheless Both has a positive typing and the Fω typing (T₀→T₀→P)→P. The two calls specialize their shared function at different constructor indices. Both actually returns h (λa x.x) (λa x.x).
* **Unknown.** Whether a positive client forces one of these incompatible domains to serve both calls in every target typing. The prescribed result T₀ is essential to the two-choice exclusion. The diameter bound at an arbitrary fixed result still excludes an unbounded set.

[Proof, exact types and constructions](proof-outline.md) · [Lean judgments](../../../../formal/Problem5/Work/Q018JointObserver.lean)

## Checks and handoff

The executable uses the base's graph builder and checks the source certificate on every class. Each graph has one cyclic vertex, marked both as a lambda result and as a function operand. Its domain cannot reach it.

| Literal subject | Classes | Root | Sole cyclic equation |
| --- | ---: | ---: | --- |
| J | 16 | 15 | 9=(1,9) |
| J with independent counts | 23 | 22 | 15=(2,15) |
| Choose | 28 | 27 | 10=(2,10) |
| Both | 20 | 19 | 8=(6,8) |

Run `PYTHONDONTWRITEBYTECODE=1 python3.11 research/work/Q018/joint-observer/replay.py`. It also compares full open β-normal forms on counts 0–8, all 81 mixed pairs, and Both at a neutral h. The unbounded conclusions are Lean theorems. Build with `cd formal && lake build +Problem5.Work.Q018JointObserver && lake env leanchecker Problem5.Work.Q018JointObserver`. [Replay](replay.py)

For #6 and #16, `unshare` applies to any term-variable renaming with equal declarations at every preimage. It becomes a test for a common domain even when every diagonal output is identical. For #18, `jointIdentity` retires the literal J I at the rigid result. The next test is whether a positive context can fix the selector callback's *declared domain* across both calls. Merely binding f once and passing both booleans allows the checked indexed typing.
