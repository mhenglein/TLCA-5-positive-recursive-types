# Current research state

**TLCA Problem 5 remains open.** Let I=λx.x and P=∀X:*.X→X. Separation is equivalent to failure of one fixed judgment, ⊢ T:P→P, on a marked, positively typed source client. A proof of failure gives the original literal term as a separator. For one recursive body, the tester itself is simply typed and the exact target is P→P→P. An equivalent search uses a closed F I where F already has a target typing. [Fixed test](research/claims/C018.md) · [Identity argument](research/claims/C015.md)

Lean proves these equivalences from the repository rules, including Fω β subject reduction. [Unconditional fixed tests](formal/Problem5/Work/SeparationCriteria.lean) · [Exact-context subject reduction](research/claims/C020.md)

For a concrete obstruction, consider a proposed domain (∀X.F X→G X)→(A→B) for I. Lean proves it is possible exactly when **one** constructor X solves F X≡βA and G X≡βB. The separate equations can each succeed while the pair fails. A positive operator still has to force this conflict across all its admissible domains. The first two-selector attempt admits an explicit typing at I. [Simultaneous matching](research/claims/C024.md) · [First attempt and open issue](research/questions/Q022.md)

Lean also characterizes **every possible Fω type of I**. Normalize the proposed type, strip its universal binders and inspect its first arrow U→V. After opening V’s universals, only constructor specialization of the single U can reach that output. This accepts the stream consumer’s P input and excludes every index of the shared selector interface. Even though the indexed interface rejects I, every operator in the nested branching family accepts I at the same simpler input P, at every depth. A separating operator must force all its argument types to fail the constructor test. [Uniform family proof](research/claims/C029.md) · [Exact spectrum and controls](research/claims/C028.md) · [All-output inner domains](research/claims/C027.md)

## What a candidate must do

1. **Pass the exact source test.** Build its arrow equations. Any cycle with an odd number of input edges rules out a positive typing. Otherwise finite positive μ types and permitted head conversions reconstruct one. [Source theorem and executable](research/claims/C010.md)
2. **Use a genuinely mixed cycle.** Some cycle must consist entirely of type classes that occur as both lambda results and the function in an application. Otherwise the same term has an Fω typing. Both folds and unfolds are needed below its first application. [Mixed-graph theorem](research/claims/C011.md) · [Earlier translation](research/claims/C003.md)
3. **Fail at a shared closed type.** At a minimal failing application F U, each child individually has an Fω typing. The function's possible closed input types and the argument's possible closed types must be disjoint across all finite constructor kinds. [Exact interface](research/work/Q001/closed-applications/proof.md)

On the separate closed S/K basis, a smallest witness must start with S applied to at least two arguments and contain at least eleven leaves. The complete search covered 5,840,806 trees. It left 224 after the graph tests. Explicit System F certificates type all 224, including the last case solved by the obstruction chat. A separate 17-leaf tree is positive and Fω-typable, and reduces to the published example 22K outside System F. This checks why targeting Fω matters beyond the finite search. [Ten-leaf evidence](experiments/records/E001.md) · [Seventeen-leaf control](research/work/Q012/round-three/sk-numeral-control.md)

## Independent next contributions

| Issue | First obligation |
|---|---|
| [#24 · Force one incompatible constructor](https://github.com/mhenglein/positive-recursive-types/issues/24) | Force both endpoint demands through one supplied value and account for every alternative typing of the same F I. [Checked first attempt](research/work/Q022/attempt.md) |
| [#28 · Finite constructor matching](https://github.com/mhenglein/positive-recursive-types/issues/28) | Turn the checked general identity criterion into one finite list of simultaneous β-matches. Treat a bound head and a rigid ambient head separately. [Scope](research/questions/Q026.md) |
| [#20 · A successor-closed input](https://github.com/mhenglein/positive-recursive-types/issues/20) | Force a single input of the two-call consumer to admit zero and be closed under successor. Packaging all successor states is consistent, and the first-field exporter accepts each finite collection. Force both demands together. [Precise obstruction](research/claims/C017.md) |
| [#16 · One shared recursive output cycle](https://github.com/mhenglein/positive-recursive-types/issues/16) | Type arbitrary mixed uses of one R = μX.D → X, with D simple, or give a specific all-kinds obstruction. Move beyond the checked shared-selector family to an arbitrary higher-order callback. [Scope](research/questions/Q014.md) |
| [#2 · A closed separating application](https://github.com/mhenglein/positive-recursive-types/issues/2) | Use the source checker and the common-domain reduction on an S-headed tree above the ten-leaf bound. Prove what forces its children to have incompatible target types. |
| [#14 · Same-term translation](https://github.com/mhenglein/positive-recursive-types/issues/14) | Handle a closed cast client beyond the shared iterator fragment. All such tests use the single assumption z : ∀X.X → X. [Client equivalence](research/claims/C012.md) |
| [#6 · Fω obstruction](https://github.com/mhenglein/positive-recursive-types/issues/6) | Force a target input and output restriction together while preserving a positive source typing. The variable-call graph and direct-replacement proofs delimit the route. [Domain classification](research/claims/C013.md) |
| [#7 · Fω rules](https://github.com/mhenglein/positive-recursive-types/issues/7) and [#8 · positive rules](https://github.com/mhenglein/positive-recursive-types/issues/8) | Check correspondence with the published calculi, including constructor syntax, contexts and the exact fold/unfold rules. [Checked constructor normalization](research/claims/C025.md) |

## Earlier controls

The earlier passes established unfold-only and fold-only translations, mutual-application and numeral controls, probe exclusions in the published untypable term, and a one-fold two-use counterexample to finite layouts. The claim records retain those proofs. [First review](reviews/first-parallel-pass.md) · [Second review](reviews/second-parallel-pass.md) · [Claim index](research/INDEX.md)

The [fourth review](reviews/fourth-parallel-pass.md) records the fixed-type reduction, stream results and their exact proof status. The [third review](reviews/third-parallel-pass.md) retains the finite-search checks. The [coordination issue](https://github.com/mhenglein/positive-recursive-types/issues/13) records chat ownership and releases. See the [contribution guide](CONTRIBUTING.md) and [bibliography](sources/README.md).
