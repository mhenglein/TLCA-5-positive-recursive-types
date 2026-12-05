# End-to-end proof outline

Date / author / session: 5 December 2026 / Codex / Q024 ordered instances
Approach and related IDs: A001; Q021 literal identity characterization; Q006 constructor boundary
Base commit: `2582496dab7df447ff1fffaae7377e5bd6fae67c`
Status: ordinary proof

## Exact input and conclusion

Let `d` be a kind context, `u` a type with `HasKind d u .star`, and `v` an
arbitrary type. The canonical variable judgment is
`HasType d [u] (.var 0) v`. The result is `Ordered d u v`, where `Ordered`
records either an elimination path from `u` or a sequence of final fresh
generalizations over the weakened declaration. Conversely, every ordered path
produces the same variable typing.

For the closed identity, Q021 supplies the exact reduction of
`HasType d [] Term.identity (.arr u v)` to the variable judgment. Therefore
`HasType d [] Term.identity (.arr u v) ↔ Ordered d u v`. If the result is an
actual nested arrow, Q006 arrow/universal disjointness removes every final
generalization, yielding `literalArrowElim`.

## Construction contracts

- `Elim d u v`: base `u`; kinded conversion; or outer universal instantiation.
- `Ordered d u v`: `Elim d u v`; or recursive `Ordered` at
  `(k :: d)` and `u.rename Nat.succ`, followed by conversion from
  `.all k b` to `v` and a kind proof for `v`.
- `elimSub` and `orderedSub`: transport the paths through a simultaneous
  kind-preserving substitution.
- `orderedConv`: append one kinded conversion.
- `orderedInst`: instantiate either path form. The generalized branch uses a
  single typed substitution `instSubTy a` to cancel the fresh variable.

No algorithm or automaton is claimed. The predicates are finite proof objects,
and their constructors expose all boundary cases.

## Route

1. **Substitution commutes with weakening — proved here.** `shiftSub` and
   `unshift` establish the two equations needed by the generalized branch.
2. **Kind preservation — proved here.** `kindInstantiate`, `elimKind`, and
   `orderedKind` show that every path has a proper target kind.
3. **Elimination substitution — proved here.** Induction over `Elim` maps
   conversion through `convSub` and instantiation through `instSub`.
4. **Ordered substitution — proved here.** The generalized branch lifts the
   substitution, uses `kindRen` for the shifted context, and rewrites with
   `shiftSub`.
5. **Instantiation — proved here.** For a direct elimination use `Elim.inst`.
   For a final generalization use Q006 `allBinderKind`, specialize the inner
   path by `instSubTy`, cancel weakening with `unshift`, and append the exposed
   conversion.
6. **Soundness — proved here.** `elimToType` and `orderedToType` construct the
   variable typing directly from the path.
7. **Completeness — proved here.** Induction on the full `HasType` derivation
   for the fixed variable excludes lambda/application cases. `gen`, `inst`,
   and `conv` map to the corresponding ordered constructors or lemmas.
8. **Identity equivalence — imported and proved here.** Q021's `literalArrow`
   reduces the closed identity typing to the variable typing. The result is
   `literalArrowOrdered`. Q006's `allNotArr` removes the generalized branch at
   an arrow target, giving `literalArrowElim`.

## Stronger claims to avoid

Do not claim that every arbitrary type has an `Elim` path from `u`; final
generalization is essential and is represented by `Ordered`. Do not claim that
the path is unique or syntax-directed. Do not claim a decision procedure or
the full Problem 5 theorem from this local identity characterization.

## Discriminating falsification

The key adversarial cases are a vacuous generalization and a scheme
`∀F:*→*.(F P)→(F P)` instantiated at the identity constructor. The module
checks both `freshVacuousGeneralization` and the actual closed identity theorem
`higherKindedInstantiation`. A missing
`unshift`, binder-kind, or arrow/universal boundary lemma would leave one of
the `orderedInst` or `literalArrowElim` branches uncheckable. Exhaustive test
enumeration is not claimed; the induction over the full typing relation is the
completeness argument.

## Review and formalization

The proof is kernel-checked by Lean 4 through the repository's Lake build. It
uses the already checked Q006 constructor-conversion boundary and Q021
literal-identity equivalence. The remaining obligation is to apply the public
ordered-instance API to the full identity spectrum in the parent obstruction
proof.
