# A higher-kinded typing for two literal Church numerals applied to K

**Result.** Write n̄ = λs x.sⁿ x and K = λx y.x. For all natural m and n, the literal term (m̄ n̄) K has an Fω type ∀a:*.a → P → … → P → a with exactly n^m copies of P = ∀X:*.X → X. It also has a positive recursive type R → R for R = μp.q → p. All applications associate to the left. The proof types the expression before term reduction. [Lean proofs](../../../formal/Problem5/Work/Q010.lean)

The case m = n = 2 reconstructs the Fω claim reported by TLCA and attributed there to Urzyczyn. This is a direct derivation. The exact derivation in the journal article was unavailable for comparison. [TLCA5, p. 1](../../../sources/originals/TLCA5.pdf) · [U97 publication](https://doi.org/10.1017/S0960129597002302)

## Fω derivation

For f : * → *, let L(f,j) = ∀a:*.a → fʲ a with f⁰ a = a. Let T(j,k) = ∀f:* → *. L(f,j) → L(f,k).

1. The numeral n̄ has type T(1,n). Under s : L(f,1) and x : a, the jth application of s instantiates its quantified type at fʲ a. It takes sʲ x to a term of type fʲ⁺¹ a. Generalize a and f. See `numeralStep`.
2. Give the first numeral m̄ type T(1,n) → T(1,n^m). Under g : T(1,n) and s : L(f,1), after j iterations gʲ s has type L(f,n^j). At the next use, instantiate the same g at the constructor λa.f^(n^j) a. Constructor β-conversion changes its domain to L(f,n^j) and its codomain to L(f,n^(j+1)). Base case n^0 = 1 uses s itself. See `numeralAtConstructors`.
3. Apply the first numeral to the second, then instantiate f with λa.P → a. Now K has type L(f,1). Applying the result to K gives L(f,n^m), whose body reduces to an arrow with the asserted number of extra arguments. See `numeralPairKTyping` and `twoTwoKTyping`.

All constructor variables bound above have kind * or * → *. This bounds the kind of quantifiers in these derivations. A lower bound for other terms or a proof of optimality for an individual member would need another argument.

## Positive derivation and checks

Every numeral j̄ has simple type (A → A) → A → A. Instantiate this schema at A = R → R for m̄ and at A = R for n̄. Under x : R the inner λy.x has type q → R. Fold once to give it type R. Thus K : R → R and the two applications give the same type to the whole term. See `positivePairKTyping`. The family includes m = 0 and n = 0. In particular 0^0 = 1 in these formulas. [Urzyczyn, lecture 13, slides 9-11](../../../sources/originals/URZ-LECTURE13.pdf)

From the repository root run:

```sh
(cd formal && lake build && lake env lean Problem5/Work/Q010.lean && lake env leanchecker Problem5.Work.Q010)
python3.11 scripts/check_formal.py
```

The family supplies comparison terms for #3 and #14. An obstruction that rejects a member contradicts its explicit Fω derivation. The construction depends on the iterator structure and supplies no typing for arbitrary positive subjects.
