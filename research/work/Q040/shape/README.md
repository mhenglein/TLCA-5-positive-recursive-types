# Q040 uniform-shape lemma

## Result

`formal/Problem5/Work/Q040UniformShape.lean` formalizes the six-label
annotation used by the all-size shape argument.  The public constructor is
exactly:

```lean
inductive Uniform {S : Type} (r f d c u t : S) : Term → S → Prop
```

Its constructors label variables with `d`, lambda roots with `r`, application
roots with `t`, and require the function, body, and argument subterms to have
labels `f`, `c`, and `u`.

The checked theorem is:

```lean
theorem dichotomy
  (scope : Q001Basis.InScope 0 m)
  (annotated : Uniform r f d c u t m v)
  (same : r = f → d = u ∧ c = t)
  (not_d_r : d ≠ r) :
  Q027NormalTest.Normal m ∨
    ∃ j, Q031FixedObserver.SimplyTyped [] m j
```

## Proof shape

* If `r ≠ f`, an application cannot have a lambda-headed function: the
  uniform function annotation would simultaneously be `f` and `r`.  Induction
  with the existing `Normal` constructors therefore proves β-normality.
* If `r = f`, use `same` to obtain `d = u` and `c = t`.
* If `c = r`, a closed root has label `r`; following the lambda-body and
  application-function paths reaches a variable, whose label is `d`.  Thus
  `d = r`, contradicting `not_d_r`.
* Otherwise assign the label `r` the simple arrow type `atom → atom` and every
  other label `atom`.  Structural induction constructs a simple typing in the
  empty context.  The `c ≠ r` branch prevents a lambda from being used at an
  application result; `d = u` supplies the argument type.

The theorem intentionally stops at the ordinary typing disjunction.  The
separate closed embeddings into `Omega.Typable` are maintained by the Q040
coordinator, so this module does not duplicate those conversions.

## Validation

From the repository root:

```sh
lake build +Problem5.Work.Q040UniformShape
```

This passed on Lean `4.33.1` at the development commit containing this file.

## Scope and limits

The result is syntax-level and independent of the positive source model.  It
uses only de Bruijn scope, the full β relation used by Q027, and the ordinary
simple typing judgment from Q031.  It does not by itself assert that a source
derivation supplies a `Uniform` annotation; that construction remains the
responsibility of the encoding/client proof.
