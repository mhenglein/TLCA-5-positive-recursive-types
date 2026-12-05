# Nested nonlinear K-client escape

## Candidate

This is a distinct boundary candidate for #52, outside the normal-head,
shared-observer, fixed-stream and single-normal-producer fragments:

```text
H = λk p a h.
      (λx. h (x a) (x a))
        ((λy. h (k y) (k y)) p)
```

Both beta binders are nonlinear. The outer redex duplicates `x`, and its
argument is itself a nonlinear redex duplicating `y` through the higher-order
supplied function `h`. The producer is therefore not beta-normal, so this is
outside the current Q058 normal-producer scope.

## Source check

Use

```text
R = μX.(o → X)
k : R → R
p : R
a : o
h : R → R → R
```

The inner producer returns `R` because both `k y` terms have type `R` and `h`
consumes two `R` values. The outer body also returns `R`, since `x : R` can be
unfolded once to consume `a : o`. The checked theorem is
`Q060NonlinearEscape.sourcePositive`.

## Target escape

Let

```text
P = ∀X. X → X
K₀ = ∀X Y. X → Y → X
H₀ = ∀X. X → X → X
```

The literal K has `K₀`. Give `k : K₀`, `p : P`, `a : P`, and `h : H₀`.

1. Instantiate `k` at `P,P`, so `k p : P → P`.
2. Instantiate `h` at `P → P`, so the inner producer has type `P → P`.
3. Bind `x : P → P`; each `x a` has type `P`.
4. Instantiate `h` at `P`; the outer body has type `P`.

Thus the literal, unreduced application has the checked Fω judgment

```text
H K : P → P → H₀ → P.
```

The theorem is `Q060NonlinearEscape.targetEscape`. It uses the literal subject;
no beta contraction or changed term is involved.

## Verdict

This family is not a separator. The higher-order supplied function and nested
nonlinear redex do not force a rejected K domain: the K principal scheme is a
single common declaration for `k`, while `h` is independently polymorphic.

The next mixed obligation must prevent this independent polymorphic
specialization, likely by making the same supplied higher-order declaration
consume outputs at incompatible constructor depths within one fixed
instantiation. A further nested redex alone is insufficient.

## Verification

From `formal/` on branch `codex/seven-q060-nonlinear-escape`:

```sh
lake build Problem5.Work.Q060NonlinearEscape
lake env leanchecker Problem5.Work.Q060NonlinearEscape
```

Both pass with Lean 4.33.1. No issue or shared registry entry was created:
the candidate is a ruled-out control, not a viable separator family.

In the integrated proof `systemFEscape` checks the stricter System F judgment and `targetEscape` embeds it in Fω. The inner β step supplies the variable p; Q061 therefore already covers exact expansion at that site. The outer argument is a non-variable and the explicit callback derivation covers the whole unreduced operator.
