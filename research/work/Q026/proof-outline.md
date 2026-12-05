# Q026 proof outline · Finite telescope and rigid-head cases

1. Use `literalArrowElim` to reduce the literal identity at an arrow whose output is itself an arrow to an `Elim` path for the declared variable.
2. Induct on the finite `Elim` derivation. Conversion composes with the induction hypothesis. Instantiation has a preceding path ending at a universal. The induction hypothesis then contradicts the rigid-input predicate.
3. Build the converse by the zero-length `Elim.base` path followed by a single constructor conversion.
4. For the indexed selector family, open its three universal binders. The remaining domain is a variable application in β-normal form. `normalAllView` proves its `NoUniversal` predicate, while `normalArrView` rejects the conversion required by `rigidMatch`.

## Corrected dependent many-binder arrow theorem

1. Define `telescope ks body` as `ks.foldr Ty.all body`, without shifting the
   body during formation. Thus `telescope [*,*] (var 1 → var 0)` is the genuine
   dependent type `∀X.∀Y.X→Y`.
2. Define `liftN` as repeated `Omega.liftSub`, and `substUnder ks s t` as
   substitution by `liftN ks.length s`. Prove `prefixSub`, the exact law for
   substitution under the residual prefix.
3. Define `Match d ks a b c e`. The empty case is
   `Conv a c ∧ Conv b e`; the nonempty case chooses one kinded `x` and
   recursively applies `substUnder` to both endpoints.
4. Prove `exposeInst`: every `Elim` is either conversion-only, or has a first
   genuine `inst` after conversion to an outer universal. Carry the kind of the
   conversion-only endpoint; this avoids assuming a general converse for
   constructor beta typing.
5. For a nonempty telescope whose body is an arrow, the conversion-only branch
   cannot reach the arrow endpoint (`allNotArr`). In the genuine branch,
   `allBinderKind` fixes the selected binder kind and body conversion.
   `prefixSub` and `prefixSpecializeKind` transport it through the argument
   substitution while preserving dependent kinding.
6. `manyArrow` combines forward extraction with the converse constructor build.
   It is quantified over an arbitrary `List Kind`, not just one or two binders.
7. The two-binder controls separately prove `∀X Y.X→Y` can reach distinct
   endpoints and `∀X Y.X→X` cannot reach the distinct endpoints `P` and `P→P`.

The remaining theorem must inspect the terminal normal head. A rigid free
head should preserve its constructor and arguments; a bound head can be
instantiated by a constant constructor, including outputs with fresh free
variables. The current branch does not claim either classification.
