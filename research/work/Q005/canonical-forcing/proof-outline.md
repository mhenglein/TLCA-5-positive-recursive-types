# Canonical forcing: proof outline

## Claim under test

The canonical representation from Q054 should be tested against a fixed
simple-erasure inclusion argument.  For every ordinary closed head

```text
Ordinary [] h (telescope lib a)
```

the term `operator lib.length h` accepts the literal K term in Curry-style
Fω when the erased input and output of each slot coincide.  If that condition
were automatic, Q054 would rule out `Target.Separation`; the control at the
end shows that it is not automatic.

## Construction

1. Erase positive recursive types to ordinary simple types.  A recursive or
   atom-headed positive type becomes one simple atom; arrows remain arrows.
2. Interpret every simple atom as the proper Fω type
   `B := forall X:*. X`.  Induction on the ordinary derivation gives an Fω
   typing of `h` at the interpreted telescope type.
3. Give K the scheme `forall A:*. A -> P -> A`, where
   `P := forall X:*. X -> X`.
4. Apply K to the interpreted `h`.  The result has type `P -> H`.
   The first identity consumes `P`; the remaining identities consume the
   finite telescope of slot signatures.  A structural `feed` lemma checks
   these applications in the exact Q054 order.
5. Abstract the distinguished argument and apply the same K scheme.

## Lean obligations

- Prove the simple-to-Fω translation and properness of all translated types.
- Prove that `feed lib.length` consumes the translated `telescope lib a`.
- Prove the context weakening needed for the closed head under the operator's
  bound variable.
- A full inclusion would let `Q054KCompleteness.complete` rule out
  `Target.Separation`; the present file deliberately stops before that step.
- Check the fold stream slot against any proposed arrow-preserving repair.

## Falsification condition

If the feed order or the translated telescope does not line up, record the
exact failed type equation and retain only the strongest checked target
typing theorem.  In particular, do not promote the conditional theorem to a
full inclusion result.
