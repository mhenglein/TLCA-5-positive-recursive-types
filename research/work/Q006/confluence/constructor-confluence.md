# Q006 constructor conversion: completed metatheory

## Result

The Lean constructor language in [`Omega.lean`](../../../../formal/Problem5/Omega.lean#L10-L55)
has Church–Rosser constructor conversion. The checked API is in
[`Q006Confluence.lean`](../../../../formal/Problem5/Work/Q006Confluence.lean):

```text
arrInjective : Conv (arr a b) (arr c d) → Conv a c ∧ Conv b d
allInjective : Conv (all k a) (all k b) → Conv a b
allBinderKind : Conv (all k a) (all j b) → k = j ∧ Conv a b
allNotArr    : ¬ Conv (all k a) (arr b c)
arrNotAll    : ¬ Conv (arr a b) (all k c)
```

These statements quantify over arbitrary `Omega.Conv` proofs. They do not
assume that a conversion proof is already in a constructor-preserving normal
form.

## Ordinary argument

1. `Par` contracts every constructor β-redex in parallel and recursively
   reduces both children of each constructor. Its beta rule reduces the body
   and argument before instantiation.
2. `tyRR`, `tySR`, `tyRS`, `tySS`, `instSub` and `instRename` establish the
   de Bruijn substitution/renaming equations needed under `all` and `abs`.
   `parRename`, `parSub` and `parInst` lift parallel reduction through those
   equations.
3. `parDiamond` is proved by induction on the first parallel step. In the
   beta/application overlap, the body and argument diamonds are joined and
   `parInst` gives the common instantiated reduct.
4. `Star` is the reflexive-transitive closure of `Par`. `strip` tiles one
   parallel step against a `Star` path; `starConfluent` then gives a common
   `Star` reduct for any two paths.
5. `convJoin` maps every `Omega.Conv` derivation to two `Star` paths to one
   common reduct. It handles symmetry and transitivity using confluence, and
   handles constructor congruence with the `star*` closure lemmas.
6. A `Star` path starting at an arrow or universal preserves that outer
   constructor and decomposes into child paths (`starArrInv`, `starAllInv`).
   Comparing the two paths in `convJoin` yields `arrInjective` and
   `allInjective`; the same inversion proves the two head forms disjoint.

This is the standard Tait–Martin-Löf parallel-reduction route to
Church–Rosser. The repository's source map records constructor confluence as
part of the Fω metatheory in [BLRU97, §§1–2](../../../../sources/originals/BLRU97.pdf)
and cites [KOZEN10, §3, Theorem 3.1](../../../../sources/originals/KOZEN10.pdf)
for a standalone β-confluence proof.

## Checks

From `formal/` with pinned Lean `v4.33.1`:

```text
lake env lean Problem5/Work/Q006Confluence.lean
lake build Problem5.Work.Q006Confluence
```

Both pass with warnings-as-errors. The file contains no `sorry`,
`native_decide`, or custom axioms.

## Scope remaining for Q006

This result covers only constructor conversion. Q006 still needs the rule-by-
rule correspondence between the implemented `Omega.HasKind`/`HasType` judgment
and the published Curry-style Fω assignment: environment weakening and
renaming, kinding preservation, type substitution, term subject reduction,
generalization/instantiation side conditions, and the exact published
translation. Those are separate premises and are not silently claimed here.
