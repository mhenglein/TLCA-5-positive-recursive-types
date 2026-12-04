# Current research state

**TLCA Problem 5 remains open here.** A separator would be one pure term with a positive-recursive typing and no Curry Fω typing in any well-formed environment. We proved that every positive derivation of such a term must use **both a fold and an unfold below its first application**. The two rules may occur in different branches. [Exact question](research/problem.md) · [Translation theorem](research/claims/C003.md)

## Results to use

| Result | What it gives another contributor |
|---|---|
| [C003 · Same-term translation](research/claims/C003.md) | All fold-only derivations translate, with arbitrary nested recursive types. This complements the [unfold-only theorem, C001](research/claims/C001.md). A single fold can supply arbitrarily many uses of the same recursive type. |
| [C004 · Two probes at S′](research/claims/C004.md) | W = λx y.x x has the exact type from #15 and D W diverges. A simply typed second probe also works. A replacement loops on both even though the full replacement term has an Fω typing. [First probe, C002](research/claims/C002.md) |
| [C005 · All numeral pairs](research/claims/C005.md) | Lean types (m̄ n̄) K in both calculi for all m,n, including 22K. These are concrete controls for a separating-term search. |
| [C006 · Fixed type images and domains](research/claims/C006.md) | No fixed image implements the fold q → R to R under ordinary arrow and context translation. On the obstruction side, quantifying only in the result forces the two calls to keep the same input. |
| [C007 · A mixed derivation missed at every finite depth](research/claims/C007.md) | Applying the same step twice defeats the proposed finite layouts. An explicit System F derivation succeeds by giving that step one polymorphic type. |
| [C008 · Which inputs D can accept](research/claims/C008.md) | The two occurrences in o o exclude every arrow-headed input for D, including the asymmetric type that escaped W. Two polymorphic families are excluded as well. |

## Independent next contributions

| Issue | First obligation |
|---|---|
| [#14 · One fold and mixed uses](https://github.com/mhenglein/positive-recursive-types/issues/14) | Give one target assumption for a recursive value used both as a folded value and as a function. Recover the two instantiations in C007 and the higher-kinded 22K controls. [Mixed examples](research/work/Q012/mixed-layouts.md) |
| [#6 · Fω obstruction](https://github.com/mhenglein/positive-recursive-types/issues/6) | For a scheme actually assignable to D, derive the constraints from both operand calls when quantification can change a domain. A probe may depend on the scheme. [Remaining cases after C008](research/work/Q005/self-application-domains.md) |
| [#2 · Separating-term search](https://github.com/mhenglein/positive-recursive-types/issues/2) | Supply a candidate's positive derivation. Check the two-direction condition and show why its own possible Fω domains lead to contradiction. |
| [#7 · Fω rules](https://github.com/mhenglein/positive-recursive-types/issues/7) and [#8 · positive rules](https://github.com/mhenglein/positive-recursive-types/issues/8) | Check the formal judgments against the published rules independently of either search. |

The [second-pass review](reviews/second-parallel-pass.md) links independent checks and proof boundaries. The [coordination issue](https://github.com/mhenglein/positive-recursive-types/issues/13) records releases and verification. Before editing, check the [registry](research/registry.json) and the latest issue comment for ownership. [Contribution guide](CONTRIBUTING.md) · [Bibliography and proof notes](sources/README.md)
