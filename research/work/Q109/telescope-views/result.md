# Q109 telescope views and the generic-declaration decision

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

## Generic-declaration decision

The substitution-aware assembly is checked in
`Q109TelescopeViewsDecision.lean`. Its public theorem is:

```lean
excludeGeneric
  (kg : HasKind d G .star)
  (good : Good d (G :: g))
  (typed : HasType d (G :: g) (.lam capturedBody) t)
  (p : HasType dp gp Term.kestrel (G.subst σp))
  (wp : Q109SharedDomain.WellSub d dp σp)
  (gpok : Good dp gp)
  (l : HasType dl gl (.lam (.app (.var 0) u)) (G.subst σl))
  (wl : Q109SharedDomain.WellSub d dl σl)
  (glok : Good dl gl) : False
```

The proof has two checked paths:

* If `G` has a genuine universal telescope ending in an arrow, `openAt`
  transports both actual operator typings through the same fresh prefix. The
  resulting declarations are passed to `Q109TelescopeObstruction.excludeOpened`
  with the two actual `Q109UnequalGaps.twoGaps`.
* Otherwise, normalize `G` and partition its head with `left = True` and
  `right = False`. `Spine.normalCount` turns the normal-form arrow-spine
  equation into a zero count. The left branch contradicts the one-argument
  occurrence of `G` in `capturedBody` using `Q104SeedSubterms.bound`. The right
  branch survives every substitution and contradicts K's two leading lambdas
  using `zeroLambdaSpineBound`.

`Q109SharedDomain.WellSub` is the explicit well-kinded-substitution interface;
`liftWell` transports it under the fresh telescope prefix. This avoids
assuming that a target typing at `G.subst σ` is already an opened arrow.

## Verification

From `formal/`:

```text
lake build Problem5.Work.Q109TelescopeViewsDecision
```

The decision module and all dependencies build successfully. The new module
contains no `sorry`; all proofs are ordinary Lean terms checked by the kernel.
`lake env leanchecker Problem5.Work.Q109TelescopeViewsDecision` and
`lake env leanchecker Problem5.Work.Q109SharedDomain` both pass. A direct
`#print axioms` audit of `excludeGeneric` reports only `propext` and
`Quot.sound`. The repository check also passes:

```text
formal checks: PASS (v4.33.1; 1684 audited declaration(s); kernel replay)
```
