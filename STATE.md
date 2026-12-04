# Current research state

TLCA Problem 5 asks whether positive recursive types can type a pure term that has no System Fω type. Both answers remain open here. [Exact statement](research/problem.md)

## What you can build on

Lean checks positive and Fω typings of the mutual-application control, and a positive typing of 22K. The published statement reports an Fω typing of 22K too. Reconstructing that typing and matching the two formal judgments against the literature are open issues. [Lean controls](formal/Problem5/Controls.lean) · [Published statement](sources/originals/TLCA5.pdf) · [Issue index](research/INDEX.md)

## Where to start

- To look for a witness, start with [Q005](research/questions/Q005.md), which separates the reusable steps in Urzyczyn’s Fω obstruction from the steps specific to his example.
- To pursue the opposite answer, start with [Q002](research/questions/Q002.md), a translation of derivations that preserves the literal term.
- To check the formal foundations, take [Q006](research/questions/Q006.md) or [Q007](research/questions/Q007.md). Each can start immediately with the rules and sources in this repository.

All research issues start unassigned. Each links its own working record, names its writable files and sets a stopping condition. The integrator owns shared files. Use the [issue tracker](https://github.com/mhenglein/positive-recursive-types/issues) for claims and the [registry](research/registry.json) for record status.

[Research plan](research/PLAN.md) · [Bibliography and proof notes](sources/README.md) · [Setup integration and verification](https://github.com/mhenglein/positive-recursive-types/issues/1)
