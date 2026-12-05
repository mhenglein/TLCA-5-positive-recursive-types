# Q006 published-rule correspondence

Status: checked correspondence for the repository's erased, non-dependent
de Bruijn presentation. This is a proof of the correspondence interface, not
yet a proof that the named syntax in the paper and `Omega` have a total
translation.

## Primary source and exact scope

The local primary source is `[BLRU97]` (`sources/originals/BLRU97.pdf`, the
edition recorded in `sources/originals/manifest.tsv`). The relevant locators
are:

- Definition 1.5, PDF p. 6: `F1` is the base rules, and `Fω` adds Higher-Order
  and Polymorphism.
- Definition 1.13, PDF p. 8: mutually defined named syntax for untyped
  lambda terms, constructors, and kinds, plus the erasing function `E`.
- Definition 1.17, PDF p. 9: the three beta rules (typed term lambda,
  constructor lambda, and untyped term lambda). No beta-eta rule is present.
- Definitions 1.20--1.21, PDF pp. 10--11: fresh named contexts, `Proj`,
  `Weak`, `Conv`, the term rules `I`, `E`, `IK`, `EK`, the constructor rules
  `C-IC`, `C-EC`, `C-IK`, `C-EK`, `C-FC`, `C-FK`, and the kind rules.
- Definition 1.21, PDF p. 11--12: the paper then identifies `Fω` as `F1 ∪`
  `Higher-Order ∪ Polymorphism`; it is the non-dependent system, not the full
  general system with the dependency rules.

The source grammar is richer than `Omega`: it has term-indexed dependent
constructors and kinds (`Πx:φ.φ`, `Πx:φ.K`) and keeps type annotations on
constructor binders. The module below therefore states the precise restricted
claim that is needed by the current Lean scaffold: erase only the vacuous
term-binder cases, represent constructor binders with separate de Bruijn
indices, and retain constructor-level polymorphism.

## Rule map

| BLRU97 Fω rule | `PublishedKind` / `PublishedType` | `Omega` rule or proof |
| --- | --- | --- |
| `Proj` for a term declaration | `PublishedType.proj` | `HasType.var`, with the declaration's `HasKind` premise |
| `Proj` for a constructor declaration | `PublishedKind.proj` | `HasKind.var` |
| `Weak` over a term declaration | `PublishedType.weakTerm` | `typeAppendWeak`; an older term declaration is appended with indices unchanged |
| `Weak` over a kind declaration | `PublishedType.weakKind`, `PublishedKind.weak` | `typeContextWeak`, `kindContextWeak`; contexts are shifted at the de Bruijn front |
| `I` | `PublishedType.intro` | `HasType.lam` |
| `E` | `PublishedType.elim` | `HasType.app` |
| `IK` | `PublishedType.polymorphicIntro` | `HasType.gen` |
| `EK` | `PublishedType.polymorphicElim` | `HasType.inst` |
| `Conv` | `PublishedType.conv` | `HasType.conv` and `Omega.Conv` |
| `C-FC` in the erased fragment | `PublishedKind.arrowForm` | `HasKind.arr` |
| `C-FK` | `PublishedKind.allForm` | `HasKind.all` |
| `C-IK` | `PublishedKind.constructorIntro` | `HasKind.abs` |
| `C-EK` | `PublishedKind.constructorElim` | `HasKind.app` |

`Ty.arr a b` is the erased form of a constructor `Πx:a.b` only when the body
does not depend on the term variable. The dependent `C-IC`/`C-EC` cases are
not silently identified with this binary constructor. Likewise, `Ty.all` is
the constructor-variable binder `Πα:K.φ`, while `Ty.abs`/`Ty.app` are its
lambda/application forms. This distinction is the main boundary of the
correspondence claim.

## Machine-checked result

`formal/Problem5/Work/Q006Published.lean` defines the rule-labelled relations
and proves both directions:

```text
publishedKindIff : PublishedKind d t k ↔ HasKind d t k
publishedTypeIff : PublishedType d g m a ↔ HasType d g m a
```

The forward direction handles the two weakening constructors in this interface. In particular,
`typeAppendWeak` appends an older well-kinded term declaration and keeps term indices unchanged. Inserting the newest term declaration in a translation of a fresh named context requires an index shift. Separately,
`typeContextWeak` and `kindContextWeak` use the existing substitution and
renaming admissibility lemmas. The reverse direction maps every `Omega` rule
to its corresponding published label and never needs an extra weakening step.

Checked from the `formal/` directory:

```text
lake build Problem5.Work.Q006Published
```

This completed successfully on the milestone commit. The module is not yet
added to the shared import/audit lists; the integrator owns those paths.

## What this proves and what it does not

The checked theorem proves a two-way derivation correspondence after the
erasure and de Bruijn representation described above. It also confirms that
the published rule is beta conversion, not beta-eta conversion: the module
uses `Omega.Conv`, whose beta generator is closed under congruence, symmetry,
and transitivity, and adds no eta axiom.

It does not yet prove the stronger statement “the paper's full named Fω and
`Omega` type exactly the same pure subjects.” That statement still needs:

1. a named-to-de-Bruijn context translation preserving declaration freshness;
2. a proof that the selected source derivations stay in the vacuous,
   non-dependent fragment represented by `Ty.arr`;
3. an inverse translation from de Bruijn contexts to legal named contexts; and
4. a treatment of the paper's `Axiom`/sort judgement, which is intentionally
   absent from the term-level `HasKind` interface.

The current result should therefore be used as the checked core of Q006, not
as a claim that the full published-target theorem is closed.

## Related evidence

`[U97]` is relevant historical context for the Fω obstruction, but the local
source map records that the full journal proof was not available for checking.
No claim here depends on U97's theorem. The source key and DOI are in
`sources/references.bib`; do not promote its abstract to a proof of this
correspondence.
