# Q021 attempt · Force one constructor at both endpoints of the literal identity

Coordinator, 5 December 2026. Base `5d34fdcc11a0bbbcf5b4191961ca76470d20d899`, using Q015 at `c00cd1cd03d2fbb0bdb82cfc10f99e0137f377c9`. Completed. [Issue #23](https://github.com/mhenglein/positive-recursive-types/issues/23)

## Exact judgment

With Δ ⊢ F,G:κ→* and Δ ⊢ A,B:*, put S=∀X:κ.F X→G X. Then

    Δ ; ∅ ⊢ λx.x : S → (A → B)
          iff
    ∃ X. Δ ⊢ X:κ  and  F X ≡β A  and  G X ≡β B.

The same X appears twice. Δ and κ are arbitrary. The two constructors can have redexes, can contain internal universal types, and can ignore or duplicate their argument.

## Proof and checks

1. For a variable declared at S, an intermediate typing has an image of one of these forms: the original scheme, an arrow F X→G X for one well-kinded X, or a fresh universal over an image. Constructor conversion is allowed throughout. Substituting constructors in this invariant also substitutes the shared witness, keeping both endpoints related.
2. At instantiation, an original scheme supplies its single witness. A fresh universal specializes the induction hypothesis under its binder. A specialized arrow is disjoint from a universal, even with intervening β expansion. At an arrow conclusion, injectivity reads off both conversions. The converse instantiates the variable once at the supplied witness and converts the result. Lean theorem `sharedMatch`.
3. In proper kinds the identity has an arrow type U→V exactly when the variable x:U has type V. For necessity weaken the closed typing of I to x:U, apply I to x, and use same-type β subject reduction at I x→x. Sufficiency is λ introduction. No normalization and no η equality are used. Lean theorems `literalArrow` and `identityMatching`.
4. Let P=∀X:*.X→X and Q=P→P. The left condition X≡βP can be solved with X=P. The right condition X→X≡βQ→Q can be solved with X=Q. Solving both would make a universal convertible to an arrow, contradicting constructor confluence. Lean theorems `incompatibleMatches` and `identityRejectsMismatchedEndpoints` check the full positive controls and exclusion.

Run `(cd formal && lake build Problem5.Work.Q021Matching)` and the integrated `python3.11 scripts/check_formal.py`. [Formal declarations](../../../formal/Problem5/Work/Q021Matching.lean) · [Review](../../../reviews/fourth-parallel-pass.md)

## Limits and next question

This classifies an infinite schema of possible inputs of I. It supplies a candidate-specific negative tool. A separator still needs an operator excluding **all** identity-compatible domains, or another complete obstruction. In particular, failure solely at this chosen type cannot prove that an application to I is untypable.

Dudenhefner's FSCD 2025 paper proves undecidability of β-matching for the pure simply typed lambda calculus. The constructor matching above allows the repository's arrow and universal constructors. A transfer of undecidability would require a separate encoding with a proof that extra constructors introduce no spurious solutions. [DUD25, §§1–2 and mechanization](../../../sources/originals/DUD25.pdf)
