# Q026 attempt · Finite telescope matching

Coordinator handoff base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`. The first multi-binder commit was withdrawn after a semantic review: its shifted recursive template made every binder vacuous. This note records the corrected theorem and controls.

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

## Corrected dependent telescope milestone

The corrected `telescope ks body` is exactly `ks.foldr Ty.all body`. For
example, `telescope [*,*] (X→Y)` is literally `∀X:*.∀Y:*.X→Y`, where the
body uses de Bruijn variables `1` and `0`. `prefixSub` proves:

~~~text
(telescope ks t).subst s =
  telescope ks (t.subst (liftN ks.length s))
~~~

`Match d ks A B C D` is the shared endpoint-choice tuple. At `[]` it is
`Conv A C ∧ Conv B D`. At `k::ks` it chooses `x` with `HasKind d x k` and
recurses on both endpoints after `substUnder ks (inst x)`.

The theorem `manyArrow` proves the exact iff for any list `ks` when the
prescribed telescope has an arrow body and the final target is an arrow. The
forward direction's `exposeInst` view distinguishes conversion-only paths from
the first real instantiation. The conversion-only branch is impossible at a
nonempty telescope because an outer universal cannot convert to an arrow.
`allBinderKind` identifies the selected binder, and `prefixSpecializeKind`
preserves the dependent kinding invariant. The reverse direction composes the
same tuple entries into `Elim` constructors.

The positive control `dependentTwoBinderArrow` proves the genuinely dependent
type `∀X:* . ∀Y:* . X→Y` at arbitrary distinct endpoints. The negative control
`sharedTwoBinderRejectsDistinct` rules out `∀X:* . ∀Y:* . X→X` at `P` and
`P→P`, using the endpoint-head obstruction `¬Conv P (P→P)`.

## Scope and limits

This still does not characterize a flexible head whose specialization can
expose a universal, nor the bound-head constant case. It also does not yet
prove the full neutral-head/bound-head disjunction for arbitrary normal
templates. The next theorem should classify the terminal normal head after
the shared tuple has been stripped.

Run:

~~~text
(cd formal && lake build Problem5.Work.Q026Telescope)
~~~

The corrected module contains no axioms, `sorry`, or bounded-search
assumptions. The targeted `lake env lean Problem5/Work/Q026Telescope.lean`
check passes.
