# Review of the first translation and obstruction results

4 December 2026. The coordinating chat reviewed two research branches. The workers supplied the conjectures, arguments and implementations. The coordinator read their final source and Lean proof terms, worked through the critical cases separately, checked the underlying publications and replayed the combined modules. Ownership of both first-pass scopes was released in the [translation handoff](https://github.com/mhenglein/positive-recursive-types/issues/3#issuecomment-7421670206) and [obstruction handoff](https://github.com/mhenglein/positive-recursive-types/issues/6#issuecomment-7421697404).

## Translation

Reviewed [39ac3d0](https://github.com/mhenglein/positive-recursive-types/commit/39ac3d0cb922a4fd998b6178ac188d2bc8a93347), including the definition of `UnfoldOnly`, the substitution identity and the exported `outerFoldsTypable` theorem.

- A binder maps to ∀ at kind star. Instantiating at that same scheme yields the mapped unfolded body. The application proof takes a common bound on free type indices for both premises. The concluding theorem also includes the types of unused context entries. Both variable occurrences retain one context.
- At an outer fold or unfold, the recovered result type may change. The abstraction rule permits rebuilding the arrow from the original domain and the recovered codomain. An application can require a specific domain, so the induction stops at an unfold-only subtree there. The target formalized is Fω; inspection of these proof terms shows they use System F syntax and rules.
- For the failed fixed-type translation, looking up g at q → S fixes its head arrow up to β-conversion and vacuous universal prefixes. Fresh generalizations cannot bind q from the context. Instantiation of a vacuous prefix leaves its body intact up to conversion. The requested S = ∀X.q → X has a nonvacuous binder. This ordinary argument uses confluence of constructor reduction via its stated encoding and leaves g typable at other types. [Kozen, §3, theorem 3.1](../sources/originals/KOZEN10.pdf)

Accepted [C001](../research/claims/C001.md) for the stated rules. A proof for a fold consumed by application remains open.

## Obstruction

Reviewed [44cdeda](https://github.com/mhenglein/positive-recursive-types/commit/44cdeda7390088b5667e8ca2e05809fa630a0c83), including the de Bruijn indices for T, J, D and free h. They agree with the cited open term. The generation and abstraction lemmas give a shared assumption for r before any outer generalization or instantiation. They permit its occurrences to instantiate differently. [KW-FSD, §4.2](../sources/originals/KW-FSD.pdf) · [BLRU97, lemma 2.8(ii), lemma 2.17 and proof of theorem 2.18](../sources/originals/BLRU97.pdf)

- Independently replayed β-contractions using capture-avoiding substitution. D V reaches (V V) V in one step. Two more steps return to that term. In contrast, V V reaches a β-normal abstraction in one step. For the second test, V F G can reach E E in six contractions, and the next contraction repeats E E. The proof needs only the existence of these sequences.
- With P = ∀X.X → X, assigning P to each variable of triple self-application permits two instantiations at P. Thus D:P → P, D I:P and D I:S → S. Reading the full replacement derivation verifies both occurrences of r use the same assumption and h stays free.
- For S′, the two closed constant functions have the required operand types. Typing V at S′ would type the second loop. In both exclusions the Lean theorems supply typing implications; the ordinary proof supplies non-typability using strong normalization. [BLRU97, theorem 2.21](../sources/originals/BLRU97.pdf)

Accepted [C002](../research/claims/C002.md) at this scope. The result leaves open other domains, other probes and other typings of a modified term.

## Formal checks and handoff

The combined axiom audit covers all twenty new public theorems. All ten Q005 declarations use only propositional extensionality. The ten Q002 declarations use propositional extensionality, and five also use quotient soundness. Exact per-theorem lists reside in the [audit inventory](../formal/audit.json). Lean checks derivations in the project's judgments. Correspondence with the source calculi remains assigned to [Q006](../research/questions/Q006.md) and [Q007](../research/questions/Q007.md).

Use the [coordination issue](https://github.com/mhenglein/positive-recursive-types/issues/13) for the final revision, CI and reproduction receipts. The [one-fold test](../research/questions/Q012.md) and the [second probe](../research/questions/Q013.md) have separate write scopes.
