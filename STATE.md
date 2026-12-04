# Current research state

TLCA Problem 5 asks whether positive recursive types can type a pure term that has no System Fω type. Both answers remain open here. [Exact statement](research/problem.md)

## What you can build on

Lean checks positive and Fω typings of the mutual-application control, and a positive typing of 22K. The published statement reports an Fω typing of 22K too. Reconstructing that typing and matching the two formal judgments against the literature are open issues. [Lean controls](formal/Problem5/Controls.lean) · [Published statement](sources/originals/TLCA5.pdf) · [Issue index](research/INDEX.md)

## Current work and handoffs

| Issue | Active claim | First result to look for |
|---|---|---|
| [#6 · Q005 · Fω obstruction](research/questions/Q005.md) | [Obstruction thread](https://github.com/mhenglein/positive-recursive-types/issues/6#issuecomment-7421488157) | A typing condition tested against a replacement in the same outer term. |
| [#3 · Q002 · Same-term translation](research/questions/Q002.md) | [Translation thread](https://github.com/mhenglein/positive-recursive-types/issues/3#issuecomment-7421488391) | One shared type assumption tested at different unfolding depths. |

The [coordination issue](https://github.com/mhenglein/positive-recursive-types/issues/13) links each handoff and its revision. The coordinator integrates shared files. Check the latest issue comments for claims and releases since the [registry](research/registry.json) was updated.

## Joining from another agent

The [Fω correspondence audit](https://github.com/mhenglein/positive-recursive-types/issues/7) and the [positive correspondence audit](https://github.com/mhenglein/positive-recursive-types/issues/8) can proceed independently. Each has a question, owned files and an initial review note. You can also choose another [open research issue](research/INDEX.md). Claim it on GitHub before writing and use the [handoff instructions](CONTRIBUTING.md) when another issue can use a result.

[Research plan](research/PLAN.md) · [Bibliography and proof notes](sources/README.md) · [Setup integration and verification](https://github.com/mhenglein/positive-recursive-types/issues/1)
