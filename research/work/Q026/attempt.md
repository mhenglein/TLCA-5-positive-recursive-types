# Q026 attempt · Finite telescope matching

Coordinator handoff base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`. This is the checked milestone for issue #28. The branch now includes both the rigid zero-step result and a many-binder arrow theorem.

## Exact result

Let `NoUniversal u` mean that no constructor β-conversion takes `u` to an outer universal. For any well-kinded proper `u`, `A`, and `B`,

~~~text
HasType d [] I (u → (A → B))
  iff Conv u (A → B)
~~~

under `NoUniversal u`.

The left-to-right proof first uses Q024's `literalArrowElim` to obtain an `Elim d u (A → B)` path. Its `base`, `conv`, and `inst` cases are then inducted. The first two cases preserve conversion from `u`. The instantiation case would require the current endpoint to convert to a universal, which contradicts `NoUniversal u` after the induction hypothesis. The converse uses the zero-length path followed by one conversion.

## Concrete consequence

The three leading constructor binders of Q014's `selectorTy b` leave the rigid neutral input `F X`, where `F` has kind `* → *` and `X` has kind `*`. Its normal form is an application headed by a variable, so Q020's normal-head theorem proves that it cannot convert to a universal. Since the requested result starts with an arrow, `rigidMatch` would require the neutral input itself to convert to an arrow. Q006's constructor confluence and `normalArrView` rule this out. The Lean theorem is `selectorInterfaceRejectsIdentity`.

## Arbitrary finite telescope milestone

`allTelescope ks body` is the dependent nested-universal template. It shifts
`body` below every binder, so it is valid for arbitrary kinds and ambient
contexts. `OuterInst d ks u v` stores one finite tuple of substitutions. Each
entry records:

1. `Conv u (∀ k. body)`, allowing conversions before the instantiation;
2. a `HasKind d (∀ k. body) *` witness for the selected constructor;
3. a `HasKind d arg k` witness for the argument; and
4. the residual tuple for `instantiate body arg`.

The theorem `manyArrow` proves the exact iff for any list `ks` when the
prescribed telescope has an arrow body and the final target is an arrow. The
forward direction's `exposeInst` view distinguishes conversion-only paths from
the first real instantiation. The conversion-only branch is impossible at a
nonempty telescope because an outer universal cannot convert to an arrow.
`allBinderKind` identifies the selected binder, and a substitution transport
lemma gives the canonical residual telescope. The reverse direction composes
the tuple entries into `Elim` constructors.

## Scope and limits

This does not characterize a flexible head whose specialization can expose a
universal, nor the bound-head constant case. It also does not yet prove the
full neutral-head/bound-head disjunction for arbitrary normal templates. The
next theorem should classify the terminal normal head after the shared tuple
has been stripped.

Run:

~~~text
(cd formal && lake build Problem5.Work.Q026Telescope)
~~~

The module contains no axioms, `sorry`, or bounded-search assumptions. The
targeted `lake env lean Problem5/Work/Q026Telescope.lean` check passes.
