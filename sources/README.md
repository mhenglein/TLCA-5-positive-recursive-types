# Bibliography and proof context

Start with the three sources named in the first three rows. Cite a key and locator, for example `[KW-FSD, §4.2, Example 4]`. The [BibTeX file](references.bib) supplies the publication details. The [originals manifest](originals/manifest.tsv) gives the download URL, exact local edition and SHA-256 of each archived PDF. Locators below refer to the named edition.

## Sources to keep beside a proof

| Key and source | What the source gives | How to use it |
|---|---|---|
| [TLCA5](originals/TLCA5.pdf), p. 1 | The exact simple positive-recursive rules, comparison with Fω and two published controls. Submitted in 1993, PDF updated in 2014. | Governs the statement. Fold and unfold leave the subject unchanged. |
| [U96](https://doi.org/10.3233/FI-1996-281213), journal abstract, pp. 197–209. Earlier [U95](https://doi.org/10.1007/3-540-60246-1_144), pp. 382–391 | Urzyczyn reports equivalence of several positive-recursive assignments at the level of typable pure terms and decidability of reconstruction. | Basis for Q004/Q007. Recover the exact systems and hypotheses before importing an algorithm or assuming full recursive-type equality. The journal proof was unavailable here. |
| [U97](https://doi.org/10.1017/S0960129597002302), journal abstract, pp. 329–358. Earlier [U93](https://doi.org/10.1007/BFb0037122), pp. 418–432 | A strongly normalizing pure term has no Fω typing. General reconstruction is undecidable. TLCA5 credits U97 for the Fω typing of 22K. | Q001/Q003/Q005/Q006/Q010. The abstracts give results. The full journal proof and its intermediate lemmas remain to be checked. |
| [URZ-LECTURE13](originals/URZ-LECTURE13.pdf), slides 7–12 | Urzyczyn gives polarity rules, the self-application control, and the recursive type that gives K the type α → α. Slide 12 switches to term constructors. | Slides 9–11 are a short reference for the positive judgment and the checked 22K derivation. |
| [KW-FSD](originals/KW-FSD.pdf), §4.2, definitions 12–14 and example 4 | Gives U in full, cites U97 for its Fω obstruction, and types its erasure using finite-set declarations. The stored file is the authors’ preprint. | Q001/Q005/Q008. Use it to fix the term and as a check on a reconstruction. Its derivation uses an extended calculus. |
| [GENTZEN93](originals/GENTZEN93.pdf), PDF p. 2, Urzyczyn’s question | The earlier session notes ask about adding positive recursive types to polymorphic assignment, including Fω. | Historical context. A term that needs both recursive types and polymorphism on the source side would fall short of TLCA5. |

### Reconstructing and ruling out Fω typings

| Key and source | Proof use and limit |
|---|---|
| [GHR93](https://doi.org/10.3233/FI-1993-191-205), abstract and Fω inference construction | A syntax-directed presentation and a reduction to higher-order semi-unification provide an alternative entry point for Q003/Q005/Q006. Check the conditional inference inputs before using the reduction for typability in any context. |
| [BLRU97](originals/BLRU97.pdf), lemma 2.8(ii), lemma 2.17, proof of theorem 2.18, theorem 2.21 | Q005 uses generation to recover a shared assumption for an abstraction and normalization to exclude a typed application that loops. Q006 can compare the published assignment rules with the scaffold. |
| [DUD25](originals/DUD25.pdf), §§1–2 and mechanization section | Defines higher-order β-matching for the pure simply typed lambda calculus and proves it undecidable. Q021 relates a local identity-typing judgment to a simultaneous matching problem over Fω constructors. Transferring a lower bound across those signatures requires another proof. |
| [KOZEN10](originals/KOZEN10.pdf), §3, theorem 3.1 | Proves confluence of untyped β-reduction. Q002 maps type constructors into this calculus to distinguish two normal forms when testing a fold at a fixed context. |
| [GIR86](https://doi.org/10.1016/0304-3975%2886%2990044-7), Appendix A.1 | Defines the finite constructor hierarchy. Q009 needs a theorem lowering the kinds of a typing for its chosen family. A stronger calculus typing a term gives no lower bound on the kinds it actually needs. |
| [KRTU99](https://doi.org/10.1006/inco.1998.2756), §3.1, pp. 13–15 | Gives the arbitrary-kind constructor grammar, named capture-free substitution, explicit α-conversion and normal-form assignment. [Full text](https://www.researchgate.net/publication/220248003_Alpha-Conversion_and_Typability) |
| [ASFP13](https://www.cl.cam.ac.uk/~amp12/papers/sysfi/sysfi.pdf), §4, Figs. 1–3, pp. 19–23 | Removing the shaded extensions gives the named Curry-style Fω rules. The author-hosted edition checked for C140 has SHA-256 `61da547c650f2747d56673c19002d8e41bbc3933dc26d90ba57bac6027bb62f3`. [Rule map](../research/work/Q006/normal-assignment/result.md) |
| [WELLS99](https://doi.org/10.1016/S0168-0072%2898%2900047-5), main System F result | Systems F and Fω already pose reconstruction problems. Undecidability alone gives no separator for this pair. |
| [WDMT02](https://doi.org/10.1017/S0956796801004245), §3.2, pp. 197–198 | Intersection types record separate uses at finitely many types. The authors show how their calculus accepts Urzyczyn’s Fω counterexample. Q104 still requires one Fω declaration for the shared raw binder. |

### Positive recursion, data and translations

| Key and source | Proof use and limit |
|---|---|
| [MEN87](https://lics.siglog.org/1987/Mendler-RecursiveTypesandTy.html) and [MEN91](https://doi.org/10.1016/0168-0072%2891%2990069-X), constraints and normalization | Track the sign of recursive occurrences, including double negatives. These papers work in second-order settings. Verify a transfer to simple positive assignment. |
| [ACP93](originals/ACP93.pdf), pp. 1–2 | The Scott numeral equations and the explicit in/out functions give Q002 and Q011 concrete tests. Compare the erased terms before using any encoded type. |
| [AF96](https://doi.org/10.1109/LICS.1996.561324), syntactic translations | Check where a translation between recursive type presentations inserts coercions. An extra lambda or application changes the subject of TLCA5. |
| [SU99](https://doi.org/10.1145/317636.317789), iterator and recursor comparison | The authors distinguish what iteration can define in a polymorphic calculus from stronger recursion principles. A result about simulating a recursor must be connected to the literal source term and allowed rules. |
| [AM04](originals/AM04.pdf), §§2–5, especially §4 and the embedding in §5 | Separates Fixω, which has higher-kinded recursive constructors, from a primitive-recursion system. The proposed failure of a reduction-preserving embedding into Fω is a conjecture. The paper proves an embedding into Fixω. |
| [STUMP14](originals/STUMP14.pdf), §1 and figures 1–3 | Gives small Parigot numerals and explicit signed-occurrence rules. Its recursive data type uses ∀. Q011 must first type its chosen term using only arrows and positive μ. |
| [DMP24](https://lmcs.episciences.org/14762), abstract and language definitions | Studies contextual, semantic expressiveness of recursive types. Q002 needs derivations of the unchanged subject in pure Fω. |

## Two starting calculations

**For a separator.** In the notation of KW-FSD §4.2, application associates to the left, and h is free.

```text
U = (λr. h (r (λf. λs. f s)) (r (λq. λg. g q))) (λo. (o o) o)
```

The argument contains direct self-application. To replace it, give a positive derivation of the new term and locate the step of the Fω exclusion proof that survives the change. The closed term `λf g h. h (f g) (g f)` is a useful test. Lean types it in both draft systems. On the Fω side both f and g can have the single type ∀X. X → X and instantiate it at itself. [Lean proof](../formal/Problem5/Controls.lean)

**For inclusion.** Slide 11 of URZ-LECTURE13 sets α = μp. q → p. Under x : α, the term λy. x has type q → α and folding gives it type α. Therefore K has type α → α, which lets the two Church numerals compose in (2 2) K. A translation needs to explain how a single Fω assumption for each bound term variable supports every use, including uses at different unfolding depths. Replacing an expression M by a term-level encoding changes the target. [Positive control](../formal/Problem5/Controls.lean) · [Q002](../research/questions/Q002.md)

The second pass gives a [direct higher-kinded derivation of 22K and all numeral pairs](../research/work/Q010/indexed-iteration.md), a [translation for every fold-only derivation](../research/work/Q012/indexed-folds.md) and [two looping probes at the second shared type](../research/work/Q013/second-probe.md). The proofs cite the published normal-form, subject-reduction and normalization steps separately from the project's Lean judgments.

## Search scope and outstanding evidence

Search date: 4 December 2026. We checked the current TLCA entry, both named journal records, conference versions, author publications and lecture material, and later work on same-term typability, recursive-type translations, constructor-order bounds, and intersection-type extensions. Searches used the paper titles, DOIs, named combinators and both notations Fω and F-omega. No primary source located here settles the exact TLCA5 statement.

The [citation table](citation-neighborhood.tsv) records every direct reference resolved by OpenAlex and every citing record it returned for the following four DOI records on this date. These are discovery records. Indexing can merge versions or give an incorrect year. Inclusion in the table does not mean we read a paper in full.

| Seed | Resolved references | Citing records |
|---|---:|---:|
| U93 | 13 | 7 |
| U95 | 4 | 13 |
| U96 | 6 | 6 |
| U97 | 47 | 31 |

To repeat the search, resolve each seed at `api.openalex.org/works/https://doi.org/{doi}`. Fetch its `referenced_works` IDs, then query `works?filter=cites:{work_id}` and paginate to the reported count. The table retains seed, direction, work ID, recorded year, title and DOI. The 127 rows correspond to 108 distinct OpenAlex identifiers. This search does not cover all unindexed manuscripts or library-only content.

The full published proofs of U96’s exact algorithm and U97’s Fω non-typability argument are still missing here. Q004 now proves a decision criterion for the TLCA source calculus independently. [Source reconstruction](../research/work/Q004/signed-graph.md) Use the DOI records or an authorized library copy for theorem-level work. Record the edition and page in Q004 or Q005 once verified. [U96 publisher](https://journals.sagepub.com/doi/10.3233/FI-1996-281213) · [U97 publisher](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/type-reconstruction-in-f/09801F71EA74861186A4952410A2AE3F)
