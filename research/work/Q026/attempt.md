# Q026 attempt · Rigid-head finite matching

Coordinator handoff base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`. This is the first checked milestone for issue #28.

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

## Scope and limits

This does not characterize a flexible head whose specialization can expose a universal. It also does not prove the desired finite matching theorem for an arbitrary leading universal telescope. The next theorem should represent one explicit kinded constructor witness and recurse under the remaining telescope.

Run:

~~~text
(cd formal && lake build Problem5.Work.Q026Telescope)
~~~

The module contains no axioms, `sorry`, or bounded-search assumptions.
