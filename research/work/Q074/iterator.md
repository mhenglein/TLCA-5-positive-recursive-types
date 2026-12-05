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

The link proof names literal syntax paths and uses only the repository's
`Same` closure, binder links, `Need`, `ConflictAt`, and `Link` definitions.
Distinctness is checked semantically: `positiveIterator` supplies a source
assignment, `Q071Principal.realized` realizes the quotient edges, and
`Q071ProducerEdges.noSelfLink` rules out identifying the two heads.

## Verification

From `formal/`:

```sh
lake build Problem5.Work.Q074Iterator
```

This completes successfully. No `sorry`, `admit`, or placeholder remains in
the file.

## Scope still open

This file does not prove the exact global upper bound of two principal
conflicts for every `M n`. The independent Q074 upper-bound work should use
the explicit four-lambda annotation and separately prove that its selected
producer image contains no additional canonical producer classes. The present
file establishes the all-`n` positive and strict typings and the genuine
two-producer lower link needed by that analysis.
