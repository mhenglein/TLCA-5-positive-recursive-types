# A same-term Fω typing for every fold-only derivation

**Q012 attempt and proof outline.** Codex same-term chat, 4 December 2026.
Base `c4e18866c5c5c12abc2de110b8a2b76f38d894ff`. This pass proves a fragment.
The full one-fold question and TLCA Problem 5 remain **UNKNOWN**.
[Issue #14](https://github.com/mhenglein/positive-recursive-types/issues/14) · [Lean module](../../../formal/Problem5/Work/Q012.lean)

**Result.** For every finite positive derivation of `Γ ⊢ M : A` containing
lookup, abstraction, application and fold, ordinary Curry Fω types the literal
`M`. Any number of folds and distinct or nested positive recursive types are
allowed. The proof covers shared bound variables and applications above the
fold. It does not require fold to occur at an argument. Alongside C001, this
implies that every positive derivation of a separator contains both an unfold
and a fold inside an application premise. The unfold need not be in that premise.
[C001](../../claims/C001.md) · [Positive rules, TLCA5 p. 1](../../../sources/originals/TLCA5.pdf)

## Construction

For each source type A, define a finite kind k(A) and a closed Fω constructor
E(A) of kind k(A) → *. A *tag* is a constructor i of kind k(A).
The type assigned to a subject is E(A) i.

```text
A is an atom or a μ type:
    k(A) = *
    E(A) = λi:*. i

A = B → C:
    k(A) = k(B) → k(C)
    E(A) = λf:k(A). ∀i:k(B). E(B) i → E(C) (f i)
```

No recursive kind equation occurs. Treat a μ type as a leaf when computing
its kind. Type constructors may have arbitrarily high finite kind.

**Precise induction hypothesis.** Fix any well-formed kind environment Δ. For
each `x:B` in Γ choose one well-kinded tag jₓ in Δ. Under the single term
context with `x:E(B) jₓ`, construct a tag j:k(A) and a typing of `M:E(A) j`.
The rule construction below is effective on the given derivation.

| Rule | Tag and target derivation |
|---|---|
| Lookup | Return the tag and type of that declaration. |
| Abstraction | Under fresh i:k(B) and x:E(B) i, translate the body at E(C) j. Discharge x and generalize i. The result is E(B → C) (λi.j) by constructor β-conversion. The old assumptions are merely weakened under i. |
| Application | Suppose the function tag is f and the argument tag is u. Convert the function type to its outer universal, instantiate at u, and apply to the unchanged argument. The result tag is f u. Both premises use the same declarations. |
| Fold to R | If the premise has target type V = E(unfold(R)) j, take V itself as the new proper-type tag. E(R) V reduces to V. No term is inserted. |

To obtain some target context for any finite Γ, take Δ empty. Seed kind * with
`∀X:*.X→X` and an arrow kind with a constant constructor returning the seed
of its result kind. This also types unused assumptions. Lean checks
`foldOnlyPositive`, `indexedTranslation` and `foldOnlyTypable`, including type
substitution, binder lifting, kinding and conversion. The ordinary types match
the arrow, universal and constructor β rules in the Curry Fω corner.
[BLRU97, §§1–2](../../../sources/originals/BLRU97.pdf)

**Failure at unfold.** If a bound variable has type R with arbitrary tag i:*,
its target type reduces to i. An unfold at `R = μp.q → p` requires a universal
arrow type for that variable. A fresh rigid i provides no such typing. The
minimal failing induction case is `r:R ⊢ r:q → R` by unfold. Even allowing a
new result tag cannot turn the rigid atom i into this universal arrow by
conversion or polymorphic instantiation. Lookup supplies i and generalization
can only add vacuous prefixes. Changing how R is represented can repair this
case. [Mixed proof and the first failing application](mixed-layouts.md)

## Closed one-fold controls, including 22K

Write `K⁺ = λx.(λz.z)(λy.x)`. In the source give x:R and y:q.
The sole fold makes `λy.x:R` as the immediate argument of `λz.z:R→R`.
Thus K⁺ has R → R. Take any finite application tree T of Church numerals
(including zero), with arbitrary parenthesization. Its literal subject T K⁺
has exactly one eligible fold and has an Fω typing.

For the source, write End(A) = A → A. A numeral has type End(End(A)) for every
valid A by repeated application of its first variable. For a tree L U, use
the left tree at End(A) and the right tree at A. At A=R this gives T K⁺:End(R).
The proof is fold-only, so the indexed theorem applies. Lean checks
`treeOneFold` and `treeOmega` for all finite trees.

There is also an explicit result type. A leaf n has value n. A tree L U of
values m and n has value nᵐ (including 0⁰=1). For any finite kind k, C:k→* and
H:k→k in a fixed kind environment, put

```text
D(C,H) = ∀i:k. C i → C(H i)
H⁰ i   = i
Hⁿ⁺¹ i = H(Hⁿ i).
```

A tree of value v has type D(C,H) → D(C,Hᵛ). For a numeral, each occurrence of
its function variable instantiates at the next index along i, H i, …, Hⁿ⁻¹ i.
Generalize i. The zero case returns its argument unchanged at C i.

For application use the kind k→k. Set Y(G)=D(C,G) and J(G)=Gⁿ. The right
induction hypothesis at fresh G, followed by generalization of G, types U at
D(Y,J). Specialize the left hypothesis at Y,J and apply L to U. Instantiate
the resulting universal at H. The result is D(C,H) → D(C,Jᵐ H), as required.
Jᵐ H is β-equal to H raised to nᵐ in every *application to an index* that
appears in D. This formulation also covers m=0 without constructor η-conversion.
The induction ranges over kinds externally. No Fω quantifier binds a kind.

Finally take k=*, C the identity and H(a)=q→a. The literal K⁺ has
`∀a:*.a→q→a` by generalization and the identity at `q→a`.
Hence the target result is `∀a:*.a→Hᵛ(a)`. This exact type calculation is
an ordinary proof. The Lean tree theorem proves existence of a typing via the
general indexed translation.

In particular `(2 2) K⁺` contracts to `(2 2) K` inside K⁺. TLCA5 reports that
22K has no System F typing. Subject reduction therefore excludes a System F
typing of this exact Q012 input. The Fω result for both subjects follows from
the fold-only proof, including `original22KOmega` for the literal published
subject. [TLCA5, p. 1](../../../sources/originals/TLCA5.pdf) · [Urzyczyn, slide 11](../../../sources/originals/URZ-LECTURE13.pdf) · [BLRU97, theorem 2.18](../../../sources/originals/BLRU97.pdf)

## Verification

From the repository root, run the targeted module and both project checks.

```sh
(cd formal && lake build +Problem5.Work.Q012 && lake env lean Problem5/Work/Q012.lean)
python3.11 scripts/check.py
python3.11 scripts/check_formal.py
(cd formal && lake env leanchecker Problem5.Work.Q012)
```

Lean 4.33.1 passed the targeted elaboration and separate Q012 kernel replay.
The Python 3.11.9 infrastructure check passed 36 tests. The formal script
passed its existing 31 audit entries. Local axiom readback covered all 18
public Q012 theorems. All use `propext`. The following eight also use `Quot.sound`.
`variableFoldsTypable`, `sharedOneFold`, `sharedRepaired`, `wrapOmega`,
`foldOnlyTypable`, `treeOmega`, `expanded22KOmega` and `original22KOmega`.
Shared import and audit changes belong to integration. The formal comparisons
use the repository's judgments. Q006 and Q007 own their full correspondence
with the literature. No term enumeration or experimental search was run.

## For Q002, Q013 and the integrator

- **Proved special case.** Use the indexed theorem to discard any purported
  separator with even one fold-only positive derivation. Use the mixed
  certificate when both directions occur. [Mixed proof](mixed-layouts.md)
- **Inference.** Counting a single eligible fold cannot bound its number of uses.
  Arbitrarily many folds at R reduce to one such site with the same Fω
  typability. This is an equivalence *between search problems* on different
  terms. Every separator claim still compares the same subject in both
  calculi. [Sharing proof and limits](sharing.md)
- **For Q013.** A looping substitute must inhabit the domain forced by each
  hypothetical typing in the same environment. A higher-kinded family may
  expose a new domain at each use. One incompatible domain, or the absence
  of a System F assignment, only eliminates that assignment or system.
  [C002](../../claims/C002.md)
- **Ruled out.** The coordinator's term `(2 (λr.r a)) (λy.x)` has no finite
  layout on its given derivation. Its literal System F typing instantiates
  one step twice at different tails. The next question is whether tracking
  that input-to-output index map handles arbitrary clients of both operations.
  [All-depth inversion and next test](mixed-layouts.md#a-positive-derivation-with-no-certificate-at-any-finite-depth)
