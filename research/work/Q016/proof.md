# A fixed identity argument for the full separation question

Fourth-pass coordinator. Q016, issue #18. Base `63a165756cb2e222d7251ff9629bfb9038d3614f`. Ordinary proof and Lean formalization. [Lean source](../../../formal/Problem5/Work/Q016Identity.lean)

## Exact input and conclusion

Use the [specified positive and Curry Fω rules](../../problem.md). Let I be the literal term λx.x. Write H Iⁿ for left application to n copies of I, with H I⁰ = H. Choose only the direction in advance. If there is any separator, there exist some valid recursive type R = μX.B with U = B[R/X], a closed simply typed H, an n ≥ 0, and a positive type assignment giving F = H Iⁿ an arrow with domain U→R (fold) or R→U (unfold), in the chosen direction. F has an Fω type, and F I has none. Conversely any such pair is a separator. In the target the decisive test is whether there are closed A,Z with ⊢ F:A→Z and ⊢ I:A.

## Construction

1. Close all free term variables of a source separator by abstraction in their context order. Opening a target typing of this abstraction gives a target typing of the original. This uses the previously checked `closePositive` and `openOfClosed`.
2. Mark each use of a recursive rule in the derivation by applying a named variable to its argument. One variable is shared by every use of the same body and direction. Its type is precisely the relevant fold or unfold signature. Copy variable, abstraction and application rules. After the replacement only ordinary simply typed arrow rules remain. Recursive types can be read as atomic labels. Collapsing these labels to a single base type also gives a usual simple typing.
3. Abstract the new variables outside the term. This is H. Its new binders have one ordinary arrow each; an original variable remains at its original de Bruijn index. At a call, the new index is the original binder depth plus the slot's position. See `fillOrdinary` and `headOrdinary`.
4. Supply I to each new binder. After these root reductions the subject is the original term with I inserted at every marked use. Contract the inserted applications, also under lambdas. This is a finite sequence of pure β steps to the original closed term. `recoverSource` proves this with capture-avoiding substitution at arbitrary depth. No η step or subject expansion is needed.
5. Fω β subject reduction transports any hypothetical typing of the completed application to the original. H is already Fω-typable. Therefore the first failed prefix has a target-typable operator F and right operand I. For the specified direction put all slots of the opposite direction first. Every prefix through those slots is target-typable by the unfold-only or fold-only translation. The first failure has the requested direction. The source types I at its conversion signature by applying the recursive rule to its bound variable. This also proves the converse. See `identityBoundary`, `directionalBoundary` and `identityDomain`.
6. When a derivation uses at most one body B, reserve exactly two slots even if one never occurs. In either order the head has type σ₁→σ₂→T. H I has a one-directional proof. If the original fails in Fω, H I I fails. Conversely take any ordinary H with this type. The positive term H I I uses B only, once inside the first identity and once inside the second. Multiple uses inside H now cost no additional recursive rules. See `firstIdentity` and `oneBodyBoundary`.

## Coverage and boundary cases

This is an existence equivalence over literal pure subjects. The constructed separator can differ from the input separator. The head and recursive body may depend on the chosen direction. The returned positive and negative judgments concern the **same** constructed subject. Empty slot sets, unused directions, duplicated slots, open source subjects, and original binders of arbitrary depth are covered. An empty library cannot yield a counterexample since its head has an ordinary typing.

The one-body theorem applies to the derivations reconstructed for Q014. Its converse concerns derivations with at most one recursive body. A constructed term may have several principal graph classes realized by the same type. Thus the converse gives no exact-one-vertex graph claim. The two application arguments have independent Fω typings, with all finite constructor kinds allowed.

## Proof dependencies and remaining work

`recoverSource`, `headOrdinary` and `firstIdentity` use only the repository rules. The equivalence theorems explicitly take `Q001Basis.SubjectReduction`. This is the standard β subject-reduction theorem for the published calculus (BLRU97, generation and subject reduction); see [source map](../../../sources/README.md) and [Lean obligation #17](https://github.com/mhenglein/positive-recursive-types/issues/17). The [integration review](../../../reviews/fourth-parallel-pass.md) records its proof for the local rules. The [integrated declarations](../../../formal/Problem5/Work/SeparationCriteria.lean) have no metatheory premise. The test still needs an incompatible closed domain, or a proof that all the required domains meet the identity's possible types.
