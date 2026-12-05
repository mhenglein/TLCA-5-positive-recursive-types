# Q074: the iterated-supplier family

## Checked result

The Lean file `formal/Problem5/Work/Q074Iterator.lean` defines the literal,
unreduced family

```text
M n = λa. (λx. xⁿ a) K
```

where `x⁰ a = a`, `xⁿ⁺¹ a = x (xⁿ a)`, and `K = λu v. u`.

It proves:

- `positiveIterator n`: every `M n` has the positive recursive type
  `R → R`, with `R = μX.(D → X)`, and the supplied `K` has the same
  endomorphism type `R → R`;
- `systemFIterator n`: every literal `M n` has a strict System F typing;
  `x` uses the one scheme `∀A B. A → B → A`, with the result type changing
  by one fixed proper arrow at each iteration;
- `linkedIterator n`: for every `n`, hence every iteration count `n+1 ≥ 1`,
  the canonical producer-only quotient has a link between two distinct
  conflicts. The first conflict is the applied `λx`; the second is the
  supplied `K`. The `Through` witness is `.refl`, because the input class of
  the first conflict is already the head class of `K`.

The general theorem `forcedLink` inverts any annotation of the literal term. The applied λx shares its input label with the supplied K. The outermost call to x selects that label. Following the two output lambdas of K selects its retained first binder. Both heads therefore conflict. On the principal quotient, `positiveIterator` gives a source realization and `noSelfLink` makes the heads distinct. The [original syntax-path proof](https://github.com/mhenglein/positive-recursive-types/blob/67bb90c/formal/Problem5/Work/Q074Iterator.lean) independently proves the canonical case.

## Verification

From `formal/`:

```sh
lake build Problem5.Work.Q074Iterator
```

This completes successfully. No `sorry`, `admit`, or placeholder remains in
the file.

## Exact graph

The occurrence proof bounds every conflict by the applied λx and the supplied K. The orientation proof shows that λx to K is the sole ordered pair of linked heads for n ≥ 1. [Upper bound](anchors.md) · [Orientation proof](../../../formal/Problem5/Work/Q074Direction.lean) · [Claim C085](../../claims/C085.md)
