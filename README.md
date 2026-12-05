# Positive recursive types versus System Fω

This repository investigates [TLCA Problem 5](research/problem.md). Can positive recursive types assign a type to a pure lambda term that admits no type at all in Curry-style System Fω? The answer is open in this workspace.

Start with the [current state](STATE.md), the [source guide and bibliography](sources/README.md), and the [hypothesis index](research/INDEX.md). Each [open research issue](https://github.com/mhenglein/positive-recursive-types/issues) gives an independent first task, its source material, write scope and evidence needed to finish it.

The current obstruction uses K=λx.λz.x. Positive recursive types let K map a type back to itself. Lean proves that Fω cannot type any nonempty sequence of K applications that returns to its starting type. A positive program that forces this cycle in every target typing would solve the problem. A tested family forces the cycle in every source assignment. System F still types the whole program, even when closed functions forward all three observed values. [Cycle proof](research/claims/C056.md) · [Tested family](research/claims/C058.md) · [Open proof obligation](https://github.com/mhenglein/positive-recursive-types/issues/52)

## Check the workspace

Install Python 3.11+ and Lean 4.33.1 with Lake. Use the two commands below from the repository root.

```sh
python3 scripts/check.py
python3 scripts/check_formal.py
```

Every separator has a closed S/K witness. Two independent enumerations and checked target typings rule out all 5,840,806 trees through ten leaves. The graph criterion decides positive typability, and a mixed cycle of lambda results used as functions is necessary for separation. [Reduction](research/claims/C009.md) · [Exact source test](research/claims/C010.md) · [Finite search](experiments/records/E001.md) · [Lean guide](formal/README.md)

The full search now has one fixed Fω judgment. Put P=∀X.X→X. A failure at P→P for a marked positive client certifies a separator. Lean now proves both directions using its own Fω subject reduction. With one recursive body a simply typed test at P→P→P suffices. [Exact fixed test](research/claims/C018.md) · [Fourth review](reviews/fourth-parallel-pass.md)

Lean also characterizes every closed type of the literal identity by constructor specialization. It rejects every index of one mixed stream selector interface and accepts the stream consumer’s separate identity input. [Complete identity criterion](research/claims/C028.md)

One open route is to force conflicting choices for a single type constructor within a positive application. Lean already rules out a specific identity domain by this method. A separate route targets a single recursive output cycle shared between abstraction and application. [Matching result and next test](research/questions/Q022.md) · [Issue #16](https://github.com/mhenglein/positive-recursive-types/issues/16) · [Research plan](research/PLAN.md)

The repository was generated from [frontier-research-template](https://github.com/mhenglein/frontier-research-template/tree/d1d207edf44fa5545d032655e00a71f520f3d2f6). Follow [AGENTS.md](AGENTS.md) for worktree ownership, evidence and independent review. The repository license applies to original project material. Linked and archived third-party sources retain their original rights.
