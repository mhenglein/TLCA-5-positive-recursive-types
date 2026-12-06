# Q106: forced ordinary roles

## Result

`formal/Problem5/Work/Q106ForcedClient.lean` checks the concrete client

```text
W = λp. λl. λx. l (l (p (p x)))
```

as the raw de Bruijn term `forcedClient`. The theorem `forcedRoles` proves the
requested source-side forcing statement:

```lean
theorem forcedRoles {i j m n : Nat} {τ : SimpleTy}
    (typed : SimplyTyped [] forcedClient
      ((atom i → atom j) → (atom m → atom n) → τ)) :
    i = j ∧ i = m ∧ i = n
```

The proof inverts the three lambda rules, then the four application rules.
The two uses of `l` force the same input and output type; the two uses of `p`
do the same; and applying `l` to `p (p x)` connects the two chains. The result is a
kernel-checked equality of all four atom labels, for every result type `τ`.

The client is also ordinary typable at
`wordTy = (o → o) → (o → o) → o → o`, with `o = atom 0`:

```lean
theorem forcedOrdinary : SimplyTyped [] forcedClient wordTy
```

## Same-term controls

`suppliedClient` is the repository's actual supplied term

```text
S(W) = λa. W K (λr. r a)
```

The file proves both controls on this exact raw term:

```lean
theorem forcedOmega : Omega.Typable suppliedClient
theorem forcedPositive : Positive.Typable suppliedClient
```

For the Omega witness, the client is definitionally the literal word with
operation list `[true, true, false, false]`: `true` is the peel/l operator and
`false` is the K/push operator. Its checked effect is `(take, give) = (0, 0)`.
The existing `Q055PushPeel.literalWordAt` proof supplies a strict System F derivation,
which is embedded into the repository's `Omega.HasType` judgment.

For the positive witness, the existing generic theorem
`Q055PushPeel.positive` is instantiated with `forcedOrdinary`; no separate
source construction or type conversion is assumed.

## Reproduction

From `formal/`:

```text
lake build Problem5.Work.Q106ForcedClient
lake env leanchecker Problem5.Work.Q106ForcedClient
```

Both commands passed. From the repository root:

```text
python3 scripts/check_formal.py
```

Passed with:

```text
formal checks: PASS (v4.33.1; 1661 audited declaration(s); kernel replay)
```

The direct axiom check reported:

```text
forcedRoles   : [propext]
forcedOmega   : [propext, Quot.sound]
forcedPositive: [propext, Quot.sound]
```

There is no `sorryAx` dependency. `forcedOmega` and `forcedPositive` inherit
the existing `Quot.sound` dependency from the reused library proofs.

## Scope

This proves a concrete four-role forcing control. It does not prove that
`suppliedClient` separates Positive from Omega: both typings are present.
Its value for issue #108 is that any proposed separating client whose ordinary
spine has this shape cannot assign the two supplied endomorphisms independent
atomic roles in the source derivation; the target proof must handle the
resulting common role.
