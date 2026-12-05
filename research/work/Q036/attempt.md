# Exact-result marker erasure

Q036, obstruction chat, 2026-12-05. Base `b7e516332310acf2285bc9217239b3f17e54516d`. Completed in the repository judgments. [Proof outline](proof-outline.md)

## Exact statement

Let `Fresh m t` mean `Q012.Marked Nat.succ 0 m t`. It shifts the old free variables to make room for z. It may wrap any subterm in z, including an already wrapped subterm. It may recurse into both sides of an application and beneath any lambda. The old binders and all source applications remain in place.

Fix any kind context Δ, any term context Γ whose entries are proper in Δ, and any constructor A. Write L=λk.k I and P=∀X:*.X→X. For every such marking,

    Δ;Γ ⊢ L (λz.t) : A    iff    Δ;Γ ⊢ m : A    iff    Δ;Γ ⊢ λz.t : P→A.

The type expression A is identical throughout. Typing witnesses ensure it is proper. Both empty contexts are allowed, and m can also be open in a nonempty Γ. The result has no normality, single-use, source-typing or kind-order premise. [Lean declarations](../../../formal/Problem5/Work/Q036MarkerRemoval.lean)

## Proof and executable check

For the reduction, generalize over a marking with index renaming r, marker c and substitution σ. Assume σ(r i)=var i for each old index and σ(c)=I. Induct on the marking to obtain σ(t) →* m. At a lambda, lifting σ preserves the nearest bound variable, shifts each old image, and still sends the shifted marker to the closed I. At a mark the literal I contracts once. The application rule reduces the two children independently. This proof does not normalize m. The two initial root contractions L (λz.t) → (λz.t) I → t[I/z] supply the exact end-to-end reduction. Fω subject reduction preserves Δ, Γ and A.

In the other direction `Q012.marksType` replays the original typing under z:P. Each use of z specializes to the type needed at that marked position. Abstract z and type the literal outer observer with I:P. The two directions are `sameResult` and `markerArrow`. `sameTypability` also handles the existential choice of well-formed ambient contexts.

`erase? c` implements the inverse operation. Under a binder it increments c. At an ordinary application it recurses on both children. An application whose immediate head is the marker drops that call and recurses on its argument. A bare marker fails. Older free-variable indices decrease by one; bound indices below c stay fixed. `eraseCertificate` proves success with result m **iff** the exact fresh marking holds. Hence a checked row needs only a computation and a typing of m:

    (checkedRow (show erase? 0 t = some m from rfl)).mpr erasedTyping

Here t is the operand **body**, so the target subject is L (λz.t). The theorem does not remove an arbitrary unmarked occurrence of z. Zero marks are allowed. The control λf x.f (z (z x)) (z x) exercises both nesting and disjoint branches under two binders; it erases to λf x.f x x. Both literal systems type its observer application at (A→A→B)→A→B (with well-formed types in the respective systems). `ambientControl` checks a shifted old variable under a binder.

## Direction for positive typing

`Source.betaPreserves` proves same-type β subject reduction for the repository's positive rules. To invert a lambda, follow the finite head-unfold path to the arrow used at the application. The fold and unfold rules remove or add one step to this path. There is no assumption that unfolding all μ types terminates. Term substitution then types the contracted body. `Source.erasesPositive` applies this result to the exact reduction above.

**Counterexample to insertion.** Take m=λf x.f x, and let t=λf x.(z f) (z x). These are two disjoint marks. The term m is simply typed, but L (λz.t) has no positive typing. In the merged source equations, both calls of z have the same output R. Their application forces R=R→S. This one input edge is an odd signed cycle. In the base Q004 quotient its index is 3 and its children are (3,4). Replaying the graph for m gives an acyclic graph. This non-typing is an ordinary application of the source graph theorem. [Signed-graph criterion C010](../../claims/C010.md)

## Verification and handoff

Build the module in `formal/` with `lake build +Problem5.Work.Q036MarkerRemoval`, then run `lake env leanchecker Problem5.Work.Q036MarkerRemoval`. The general transfer, source preservation, and inverse-erasure algorithm are Lean proofs. The independent [raw-row replay](check_rows.py) generates and checks one Lean marking witness for each of the 35 size-17 operands pinned on #37:

    git show a4df351bcc45c38dfb878754db4ca0006b3dc912:research/work/Q034/results/sites-through-17.jsonl | python3.11 research/work/Q036/check_rows.py

This finite check establishes the marking per row. The [separate #37 proof](https://github.com/mhenglein/positive-recursive-types/blob/80672a66c2907def5080d03bac213722aead5ad7/formal/Problem5/Work/Q035LetReplay.lean) provides closed target typings for all 35 original applications. A target failure on m would transfer back to the literal row too; source positivity of that row must be established independently.
