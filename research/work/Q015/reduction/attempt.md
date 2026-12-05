# Attempt

Date / author / session: 2026-12-05 / Codex subject-reduction worker / Q015
branch session
Approach ID (`Axxx`): A015-SR
Base commit: `63a165756cb2e222d7251ff9629bfb9038d3614f`; constructor boundary
merged from Q006 commit `a188b03e7d1710f81f70f72fc57c28fccdb4e0f6`
Status: completed

## Exact question

Preserve an exact `Omega.HasType d g m a` judgment across one
`Q013.Beta m n` step, under a well-kinded term context, and derive the
corresponding `Omega.Typable` result.

## Assumptions and definitions

The calculus is the repository's `Omega.HasKind`, `Omega.HasType`,
`Omega.Conv`, `Q013.renameTerm`, `Q013.substTerm`, and `Q013.Beta`. The local
context invariant is

```text
Good d g := ∀ i a, g[i]? = some a → Omega.HasKind d a .star
```

The only external conversion boundary is the checked Q006 API:
`arrInjective`, `allInjective`, `allBinderKind`, `allNotArr`, and `arrNotAll`.

## Method

1. Prove type renaming, type substitution, conversion substitution, and
   typing substitution through `gen`.
2. Prove term renaming under arbitrary de Bruijn context embeddings.
3. Prove typed capture-avoiding term substitution, including the lifted
   substitution under a lambda and the type-context shift under `gen`.
4. Define `LambdaView`. A lambda typing has a conversion-equivalent view that
   is either an arrow with a typed body or an outer universal view.
5. In `inst`, case-split the view first. The arrow case is impossible by
   `allNotArr`; the universal case uses `allBinderKind` and `allInjective`,
   then applies the generic type-substitution view theorem.
6. In the beta root case, case-split the function view first. The universal
   case is impossible by `arrNotAll`; the arrow case uses `arrInjective`,
   converts the argument to the exposed domain, and applies term substitution.
7. Induct over the typing derivation for the root, lambda, left, and right
   beta rules. Convert the final result back to the original type.

## Result and evidence

`lake build Problem5.Work.Q015Reduction` passes with Lean 4.33.1 and
warnings-as-errors. The module contains:

```text
lambdaView
fullBetaRoot
subjectReduction
typableSubjectReduction
```

`subjectReduction` preserves the exact `d`, `g`, and result type `a` when
given `Good d g`; `typableSubjectReduction` preserves the same witness
context and discharges the ordinary membership-form context invariant.
The public `q001BasisSeparation` and `q001ClosedDomainCriterion` declarations
instantiate the existing Q001Basis corollaries with this wrapper.

The Q006 dependency was built first with
`lake build Problem5.Work.Q006Confluence`. `git diff --check` passes, and the
module has no `sorry`, `native_decide`, or custom axiom.

## Limits

This commit does not edit `Q001Basis.lean` or its shared audit ledgers. The
coordinator can use the two exported Q001 corollaries directly, or replace the
existing `SubjectReduction` premise in the shared basis file during
integration. The theorem is for the implemented Omega judgment; the
published-rule correspondence remains a separate Q006 scope item.

## Next question

Integrate `typableSubjectReduction` into Q001Basis and rerun the repository's
full formal audit without changing the theorem's exact-context statement.
