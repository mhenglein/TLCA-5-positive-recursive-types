# Q090 numeral-tree target typing

Date / author / session: 2026-12-06 / Codex Q090 target half
Approach and related IDs: Q089Numeral, C108, Q010 numeral constructor lift
Base commit: `fe7d931e5433d723f5c9e994edb66076920cd870`
Status: checkpoint 1: higher-kinded numeral core checked; pair composition remains

## Exact input and conclusion

For natural numbers `m` and `n`, type the original unreduced subject

```text
Q089Rechoose.use (Q010.numeral m Q010.numeral n)
```

with the same raw term on the target side.  The proof must use one declaration
for the bound `s`, and that declaration must serve both `s K` and
`s (lambda r. r a)`.  The first checkpoint is an exact `Omega.HasType`
derivation for every pair `(m,n)`, including `(0,0)`, `(0,1)`, `(1,0)`, and
the unreduced `(2,2)` control.

The stronger target is a finite application tree of literal Church numerals.
If `tree` is a binary application tree, produce one target derivation for
`Q089Rechoose.use (tree.term)` with an indexed result type.  A bounded tree
result is useful even if a uniform result family needs a separate constructor
argument.

## Imported construction

Q089Numeral gives one shared binary declaration

```text
common n = forall C : * -> * -> *.
  method (ctor 0) 1 -> method (ctor 0) n
```

where `method C n` reverses a stack of `D` arrows and `C` tracks the shared
step.  Its `twoUses` theorem instantiates the same declaration once at the
push projection and once at the peel projection.

For a pair of numerals, the outer numeral cannot simply use `common n` as its
step.  The intended lift is one-dimensional: quantify a constructor `F : * ->
*` whose values are inner bidirectional methods, type the inner numeral
polymorphically over `F`, and let the outer numeral iterate that indexed
method.  The constructor substitution must preserve the two projections at
the final `use` site.

## Route

1. Reproduce the Q089 binary method locally with names visible in this module,
   or request exact helper visibility if importing Q089Numeral is insufficient.
2. Define a unary indexed family `inner F` whose application at a type `X`
   is the Q089 `common`-style method for `X`.  Prove its kind and its one-step
   arrow shape.
3. Prove an inner numeral theorem quantified over `F`, using the same
   constructor-power pattern as `Q010.numeralAtConstructors`.
4. Prove an outer numeral theorem that consumes the inner numeral and returns
   the final shared declaration.  Instantiate the same returned declaration at
   the K and peel projections in the exact unreduced `use` syntax.
5. Check the pair theorem at all natural `m,n`, then add explicit controls for
   `(0,0)`, `(0,1)`, `(1,0)`, and `(2,2)`.
6. For a finite tree, define a recursive constructor family indexed by the
   tree's right/left application depths.  Prove a structural substitution lemma
   for the target derivation; do not beta-normalize the subject.

## Stronger claims to avoid

- Do not claim that every tree has one *fixed* result type.  The result may
  depend on the tree's application shape and counts.
- Do not reuse a positive source derivation as an F-omega proof.  Every
  polymorphic constructor application, kind premise, and conversion must be
  explicit in `Omega.HasType`.
- Do not type only the beta-normal form.  Q090 asks for the original unreduced
  application tree inside `use`.

## Discriminating falsification

First test pair counts `(0,0)`, `(0,1)`, `(1,0)`, `(1,1)`, `(2,2)`, and
`(2,3)`.  Inspect the exact type of the argument passed to the `s` binder and
the exact target types used by K and peel.  A failed pair construction is
UNKNOWN until the constructor family has been checked for kind and conversion
mistakes.  A successful pair theorem does not establish the finite-tree claim.

## Review and formalization

The semantic risk is that the outer numeral needs a constructor family whose
instances remain compatible with both projections after the inner numeral is
substituted.  Formalization is required to expose the kind-index and all
constructor conversions.  The remaining obligation is the structural finite
tree substitution theorem.

## Checked checkpoint 1

`formal/Problem5/Work/Q090NumeralTrees.lean` now contains a kernel-checked
generic theorem (private to the work file): for any kind `k`, any well-kinded
family `P : k -> *`, and any natural number `n`, the literal Church numeral
has type

```text
forall F : k -> k.
  (forall x : k. P x -> P (F x)) ->
  (forall x : k. P x -> P (F^n x))
```

The induction types each successive application of the shared method at the
indexed type `F^j x`.  The proof also checks kind weakening and constructor
substitution in arbitrary finite kind contexts.  This closes the generic
inner/outer interface needed by the parent construction.

The next conversion obligation is explicit: define the outer family
`Q(F) := forall x. P x -> P (F x)`, instantiate the outer numeral at
`F := (lambda H. H^n)`, and show that the inner numeral's checked type is
`forall H. Q H -> Q (H^n)`.  Specializing the resulting type at `D` gives the
Q089 shared declaration.  No pair theorem was claimed at this first
checkpoint.

## Checked checkpoint 2

The follow-up is now kernel-checked in the same work file.

- `bidirNumeral` proves the inner two-rail theorem for every `n`, directly on
  the raw `Q010.numeral n` subject.  Its method binder is one declaration
  `Bidir(C,F)`, and the result is `Bidir(C,F^n)`.
- `pairCommon` types the unreduced subject
  `app (numeral m) (numeral n)` at a single polymorphic declaration.  The
  outer numeral iterates the inner indexed method at kind `* -> *`; no subject
  normalization is used.
- `pairUse` types the original unreduced
  `Q089Rechoose.use (app (numeral m) (numeral n))`.  The one `n` declaration
  is instantiated once at the left projection for K and once at the right
  projection for the peel.  The exact output type is allowed to depend on
  `(m,n)` through the nested constructor substitution.
- Explicit kernel-checked controls are named `pair00`, `pair01`, `pair10`, and
  `pair22`.  The theorem `pairUse` covers all natural pairs.

## Checked checkpoint 3

The pair interface is now public at the module boundary:

- `pairCommon (m n)` exposes the exact common-declaration judgment for the raw
  pair `app (numeral m) (numeral n)` at `pairCommonTy m n`.
- `allPairs (m n)` exposes the existential target judgment for the exact
  unreduced `Q089Rechoose.use (app (numeral m) (numeral n))`.

The type-family definitions `pairInputTy`, `pairOutputTy`, and `pairCommonTy`
are public so downstream work can inspect or instantiate the declaration.
The finite application-tree generalization remains open.

The checked pair proof isolates the needed induction interface: each
application node must
compose the indexed `F -> F^n` declaration and preserve the two projection
specializations at the final `use` site.
