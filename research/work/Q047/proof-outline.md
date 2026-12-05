# Proof outline: Q047

## Invariant

For a variable declaration `Uᵢ`, every derivation at a finite spine target
`Uⱼ` has either `i = 0` or `i = j`.

## Constructor and telescope cases

- `singleton` removes irrelevant term-context entries while preserving the
  literal variable subject and all constructor rules.
- Wrapping a positive target derivation in one lambda exposes the source as the
  one-binder telescope `∀X.X → Uᵢ`.
- Q026 `manyArrow` returns one shared constructor witness.  The endpoint for
  the codomain is `Conv Uᵢ Uⱼ` after closed-spine substitution.
- Q020 normalization plus the arrow-spine count proves `Conv Uᵢ Uⱼ` only when
  `i = j`.  Instantiating an assumed `U₀` result at `U₀ → Uᵢ₊₁` yields the
  impossible `i = i+1`.

The reverse direction is direct lookup for equal positive indices and one
instantiation for the polymorphic `U₀` declaration.
