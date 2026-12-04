# Positive recursive types versus System Fω

This repository investigates [TLCA Problem 5](research/problem.md). Can positive recursive types assign a type to a pure lambda term that admits no type at all in Curry-style System Fω? The answer is open in this workspace.

Start with the [current state](STATE.md), the [source guide and bibliography](sources/README.md), and the [hypothesis index](research/INDEX.md). Each [open research issue](https://github.com/mhenglein/positive-recursive-types/issues) gives an independent first task, its source material, write scope and evidence needed to finish it.

## Check the workspace

Install Python 3.11+ and Lean 4.33.1 with Lake. Use the two commands below from the repository root.

```sh
python3 scripts/check.py
python3 scripts/check_formal.py
```

The [Lean guide](formal/README.md) covers installation, individual modules, axiom auditing and clean-clone reproduction. The [translation theorem](research/claims/C003.md) requires both recursive rules below the first application of a separator. The [second probe](research/claims/C004.md) settles a specific Fω domain, the [argument inside D](research/claims/C008.md) excludes all arrow-headed input types, and a [mixed example](research/claims/C007.md) rules out one finite translation strategy. The [research plan](research/PLAN.md) gives the open questions.

The repository was generated from [frontier-research-template](https://github.com/mhenglein/frontier-research-template/tree/d1d207edf44fa5545d032655e00a71f520f3d2f6). Follow [AGENTS.md](AGENTS.md) for worktree ownership, evidence and independent review. The repository license applies to original project material. Linked and archived third-party sources retain their original rights.
