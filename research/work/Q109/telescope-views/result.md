# Q109 telescope views

## Checked result

`formal/Problem5/Work/Q109TelescopeViews.lean` now exposes the telescope
opening operation needed by the generic-head proof.

The central interfaces are:

```lean
under : List Kind → (Nat → Ty) → Nat → Ty
renameCtx : Nat → List Ty → List Ty

telescopeGood :
  (ks : List Kind) → Good d g →
    Good (ks.reverse ++ d) (renameCtx ks.length g)

openLambdaSubst :
  (ks : List Kind) → (a b : Ty) → (s : Nat → Ty) →
  HasType d g (.lam body) ((telescope ks (.arr a b)).subst s) →
  ∃ a' b',
    Conv (a.subst (under ks s)) a' ∧
    Conv (b.subst (under ks s)) b' ∧
    HasType (ks.reverse ++ d) (renameCtx ks.length g)
      (.lam body) (.arr a' b')

kestrelOpen : same interface with `Term.kestrel`
peelOpen : same interface with `Q055PushPeel.peel`
unaryApplicationOpen : same interface with `.lam (.app (.var 0) u)` for
  arbitrary captured `u`
```

The `renameCtx` output is the actual term context after opening the
constructor binders. It keeps captured term variables in scope. The separate
`telescopeGood` theorem supplies `Q015Reduction.Good` for that context.

`properLambdaShape` is the checked strict-endpoint shape theorem:

```lean
properLambdaShape
  (proper : Proper d t)
  (typed : HasType d g (.lam body) t) :
  ∃ ks a b,
    Conv t (telescope ks (.arr a b)) ∧
    Proper (ks.reverse ++ d) a ∧
    Proper (ks.reverse ++ d) b ∧
    HasType (ks.reverse ++ d) (renameCtx ks.length g)
      (.lam body) (.arr a b)
```

`kestrelProperShape` and `peelProperShape` specialize this to K and L. This
proves that a proper declaration admitting either operator is convertible to a
finite telescope ending in a proper arrow. `GenericArrowCall` and
`ambientVariableCannotCall` record the complementary fact that a proper
ambient variable head cannot itself be typed as an arrow operator.

The unrestricted theorem `hasKindTelescopeOrZeroSpine` removes the strict-F
restriction. For every `HasKind d G star`, it gives either

```lean
∃ ks A B,
  Conv G (telescope ks (.arr A B)) ∧
  HasKind (ks.reverse ++ d) A .star ∧
  HasKind (ks.reverse ++ d) B .star
```

or a beta-normal `N` with `Conv G N` and `arrowSpine N = 0`. This is the exact
normal-form split needed by the remaining Q111 argument. The zero-spine case
is not silently treated as a telescope: it must be discharged by the caller's
seed-arity bound or the lambda-bound branch of `Q103JointFamily`.

Two small bridges make that boundary explicit. `oneCallNotZeroSpine` turns a
real `Q104SeedSubterms.Contains` occurrence with one ordinary argument into
the negation of `Spine false (fun _ => True) G 0`. `zeroLambdaSpineBound`
applies the other Q103 branch to any typed term and records the resulting
leading-lambda bound at zero.

## Proof boundary

The module proves the opening and proper-declaration shape once the typing
premise is at the declaration being opened. It does not silently identify an
ambient substitution with the original declaration. For a premise of the form
`HasType d g K (G.subst σ)`, the assembly still needs the separate head-normal
argument that rules out a locally bound neutral head (`∀X.X`-style) and an
ambient neutral head. Q026 already supplies the relevant checked controls:
`Q026Telescope.boundHeadArrow` for a locally bound head and
`Q026Telescope.ambientSpecializationRigid` for an ambient-neutral head after
bottom specialization. This distinction is intentional: substitution-aware
nonemptiness is the remaining theorem, while the telescope opening operation
and unrestricted normal-form split are fully kernel checked here.

## Verification

From `formal/`:

```text
lake build Problem5.Work.Q109TelescopeViews
```

The build completed successfully. The module contains no `sorry`, and all
proofs are ordinary Lean terms checked by the kernel. A leanchecker and axiom
audit are still required on the final pushed commit.
