# Canonical forcing attempt

## Status

Checked on branch `codex/q005-canonical-forcing`, based on
`babbf5301b130bea353fe04d0188a2ef0b2c7f57`.

The fixed simple-erasure translation is proved for the homogeneous-slot
subcase, but it does not prove full inclusion.  A positive recursive stream
slot is a checked counterexample to the translation's missing premise.  The
fold direction gives the sharp all-kinds identity obstruction.

## Checked result

`formal/Problem5/Work/Q005CanonicalForcing.lean` proves
`canonicalTarget`: if

```text
Ordinary [] h (telescope lib a)
```

and every slot has equal erased Fω endpoints, then
`operator lib.length h` applied to K is Fω typable.

The construction is explicit:

1. Erase each positive atom or μ-headed type to the simple atom `0`, while
   preserving arrows.
2. Interpret the simple atom as `B = forall X:*. X`.
3. Type K at `forall A:*. A -> P -> A`, with
   `P = forall X:*. X -> X`.
4. Apply K to the closed head, consume the first `P` with I, then consume the
   slot telescope with I.  The feed order is checked by `feedTranslated`.

This is a real Curry-style Fω derivation in the repository's `Omega.HasType`
rules.  The proof does not use the Q054 target theorem as an assumption.

## Sharp failure of the uniform-erasure claim

`foldStreamSlot` is the fold-true slot whose body is `o -> X`:

```text
R = mu X. (o -> X)
slot.input  = o -> R
slot.output = R
slot.signature = (o -> R) -> R
```

`streamSlotValid` is Lean-checked.  Under the fixed erasure, the endpoints are

```text
B -> B             and                 B
```

and `foldStreamSlotBreaksDiagonal` proves they are unequal as raw Fω types.
Moreover, `foldStreamIdentityRejected` proves, using the all-kinds
`Q022Callbacks.noAnswerContraction` theorem, that literal I cannot have the
required type `(B -> B) -> B` at any kind context.  This is a sharp control
for the fixed translation, not a separation proof: the target may use a
different typing of the same head, or a per-slot type family.

The stronger theorem `homomorphicFoldStreamIdentityRejected` abstracts over
the atom interpretation.  Any interpretation that preserves arrows and maps
the stream unfolding to the corresponding arrow is rejected at this slot.
Thus changing only the chosen Fω atom cannot repair this obstruction.

The impossibility is the repository's established all-kinds callback result
`Q022Callbacks.noAnswerContraction` (claim [C034](../../../claims/C034.md)):
for all proper `A` and `Q`, I cannot have type `(A -> Q) -> Q`.  Its proof
uses the rigid normal-size and constructor-conversion facts recorded in
[C019](../../../claims/C019.md).  This contribution reuses that theorem;
it does not claim a new general identity spectrum result.

This is related to the earlier fixed-image obstruction [C006](../../../claims/C006.md),
which rules out assigning a bare `g : Q -> S` the result type `S` under a
fixed arrow-preserving translation.  The new Lean check is at the actual Q054
identity telescope: `foldStreamIdentityRejected` rejects literal I at the
exact `Slot.signature`, and `homomorphicFoldStreamIdentityRejected` packages
the same rejection for every arrow-preserving interpretation.  Separately,
`canonicalTarget` checks the full Q054 operator applied to K in the diagonal
slot subcase.  These are direct canonical-telescope statements, not a claim
that C006 alone settles arbitrary target typings.

## Why this matters for #6

The exact K-spectrum results (#52 and Q049/Q050) do not force the fixed erased
domain.  The first obstruction occurs at a slot signature whose recursive and
unfolded endpoints have different finite Fω shapes.  A successful full proof
must therefore either:

- find a parametric per-slot interpretation that makes every required identity
  input admissible, or
- prove that at least one non-diagonal slot survives every possible Fω typing
  of the canonical head.

The second route remains the promising all-kinds direction.  The fold stream
slot is the smallest precise control for testing it, while the Lean theorem
only rules out this fixed erased-endpoint construction.

## Reproduction

From `formal/`:

```sh
lake build Problem5.Work.Q054KCompleteness
lake env lean Problem5/Work/Q005CanonicalForcing.lean
```

The file compiles with no errors and no `sorry` declarations.  The checked
control theorem is `foldStreamIdentityRejected`.
