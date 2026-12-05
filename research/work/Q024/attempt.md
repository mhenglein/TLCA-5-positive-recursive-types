# Attempt

Date / author / session: 5 December 2026 / Codex / Q024 ordered instances
Approach ID (`Axxx`): A001
Base commit: `2582496dab7df447ff1fffaae7377e5bd6fae67c`
Status: completed

## Exact question

For `u` of kind `*`, characterize every `Omega.HasType d [u] (.var 0) v`
without assuming a syntax-directed derivation. The characterization must
remain useful after the variable is used as the domain of a literal identity.

## Assumptions and definitions

`Elim d u v` starts at `u` and allows only:

1. the base path `u`;
2. conversion to a kind-`*` target; and
3. instantiation of the current outer universal with a term of its binder kind.

`Ordered d u v` is an `Elim` path or a path obtained by entering one fresh
universal in the weakened context, typing `u.rename Nat.succ`, and converting
the final universal to `v`. Its `gen` constructor can recur, so it represents
all final generalization layers while keeping the order explicit.

The proof uses Q006's checked `allBinderKind`, `allNotArr`, and `arrNotAll`,
Q001Basis's kinded substitution/renaming lemmas, and Q021's
`literalArrow` theorem. Constructor conversion is always accompanied by the
kind proof required by the local `HasType` relation.

## Method

1. Prove the commuting equation for weakening and a kinded substitution, then
   prove substitution stability for `Elim` and `Ordered` by induction.
2. Prove `orderedInst`. In the elimination branch, use `Elim.inst`. In the
   generalization branch, use `allBinderKind` to expose the universal binder,
   substitute the requested argument into the weakened derivation, cancel the
   fresh variable, and apply `orderedConv`.
3. Prove that every elimination path gives a typing of the variable and that
   every ordered path gives a typing by recursively applying `HasType.var`,
   `HasType.conv`, `HasType.inst`, and `HasType.gen`.
4. Induct over an arbitrary variable typing. Lambda, application, and neutral
   term cases are impossible for the fixed variable. A `gen` case enters the
   weakened `Ordered` branch; `inst` uses `orderedInst`; and `conv` uses
   `orderedConv`.
5. Import Q021's exact literal-identity equivalence. The first equivalence is
   `literalArrowOrdered`; case analysis with Q006's arrow/universal
   disjointness turns an ordered arrow target into `Elim`, giving
   `literalArrowElim`.

Independent check: `(cd formal && lake build
Problem5.Work.Q024OrderedInstances)`.

## Result and evidence

`PASS`. The kernel checks all definitions and theorems in
[`Q024OrderedInstances.lean`](../../../formal/Problem5/Work/Q024OrderedInstances.lean):

```text
literalArrowOrdered :
  HasType d [] Term.identity (.arr u v) ↔ Ordered d u v

literalArrowElim :
  HasType d [] Term.identity (.arr u (.arr a b)) ↔ Elim d u (.arr a b)
```

The module also checks `freshVacuousGeneralization`,
`higherKindSchemeKind`, and `higherKindedInstantiation`. The last theorem is
an actual closed literal-identity judgment at
`(∀F:*→*. (F P)→(F P)) → (P→P)`, with `F` instantiated by the identity
constructor and both β-redexes converted. The proof contains no `sorry`, custom
axiom, or decision shortcut.

## Limits

This result characterizes variable typings and literal identity typings. It
does not prove the original Problem 5 separation theorem, normalize arbitrary
types, or decide whether a type has an ordered instance. It also does not make
the `Elim` path syntax-directed: conversion and instantiation may still occur
in arbitrary legal order.

## Next question

Use `literalArrowOrdered` and `literalArrowElim` to characterize the full
identity spectrum needed by the fixed-type obstruction, then connect that
spectrum to a positive recursive client.
