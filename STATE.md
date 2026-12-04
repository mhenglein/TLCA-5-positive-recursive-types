# Current research state

**TLCA Problem 5 remains open.** If a separating term exists, one exists as a closed application tree over S = λf g x.f x (g x) and K = λx y.x. We ruled out every such tree with ten or fewer leaves. A smallest witness must start with S applied to at least two arguments. [Full reduction](research/claims/C009.md) · [Head restriction](research/claims/C014.md) · [Search and verification](experiments/records/E001.md)

## What a candidate must do

1. **Pass the exact source test.** Build its arrow equations. Any cycle with an odd number of input edges rules out a positive typing. Otherwise finite positive μ types and permitted head conversions reconstruct one. [Source theorem and executable](research/claims/C010.md)
2. **Use a genuinely mixed cycle.** Some cycle must consist entirely of type classes that occur as both lambda results and the function in an application. Otherwise the same term has an Fω typing. Both folds and unfolds are needed below its first application. [Mixed-graph theorem](research/claims/C011.md) · [Earlier translation](research/claims/C003.md)
3. **Fail at a shared closed type.** At a minimal failing application F U, each child individually has an Fω typing. The function's possible closed input types and the argument's possible closed types must be disjoint across all finite constructor kinds. [Exact interface](research/work/Q001/closed-applications/proof.md)

The complete search covered 5,840,806 trees. It left 224 after the graph tests. Explicit System F certificates type all 224, including the last case solved by the obstruction chat. A separate 17-leaf tree is positive and Fω-typable, and reduces to the published example 22K outside System F. This checks why targeting Fω matters beyond the finite search. [Ten-leaf evidence](experiments/records/E001.md) · [Seventeen-leaf control](research/work/Q012/round-three/sk-numeral-control.md)

## Independent next contributions

| Issue | First obligation |
|---|---|
| [#16 · One shared recursive output cycle](https://github.com/mhenglein/positive-recursive-types/issues/16) | Type arbitrary mixed uses of one R = μX.D → X, with D simple, or give a specific all-kinds obstruction. Recover C007 as a control. [Scope](research/questions/Q014.md) |
| [#2 · A closed separating application](https://github.com/mhenglein/positive-recursive-types/issues/2) | Use the source checker and the common-domain reduction on an S-headed tree above the ten-leaf bound. Prove what forces its children to have incompatible target types. |
| [#14 · Same-term translation](https://github.com/mhenglein/positive-recursive-types/issues/14) | Handle a closed cast client beyond the shared iterator fragment. All such tests use the single assumption z : ∀X.X → X. [Client equivalence](research/claims/C012.md) |
| [#6 · Fω obstruction](https://github.com/mhenglein/positive-recursive-types/issues/6) | Force a target input and output restriction together while preserving a positive source typing. The variable-call graph and direct-replacement proofs delimit the route. [Domain classification](research/claims/C013.md) |
| [#7 · Fω rules](https://github.com/mhenglein/positive-recursive-types/issues/7) and [#8 · positive rules](https://github.com/mhenglein/positive-recursive-types/issues/8) | Check correspondence with the published calculi, including constructor normalization and the exact fold/unfold rules. |

## Earlier controls

The earlier passes established unfold-only and fold-only translations, mutual-application and numeral controls, probe exclusions in the published untypable term, and a one-fold two-use counterexample to finite layouts. The claim records retain those proofs. [First review](reviews/first-parallel-pass.md) · [Second review](reviews/second-parallel-pass.md) · [Claim index](research/INDEX.md)

The [third review](reviews/third-parallel-pass.md) records the new results, independent checks and remaining proof obligations. The [coordination issue](https://github.com/mhenglein/positive-recursive-types/issues/13) records chat ownership and releases. See the [contribution guide](CONTRIBUTING.md) and [bibliography](sources/README.md).
