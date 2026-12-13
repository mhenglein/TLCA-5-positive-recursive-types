# Q108: unary reserve handoff

## Checked extension

`formal/Problem5/Work/Q108UnaryReserve.lean` adds a captured-result family
outside the literal `wordBody` and `Program.client` conclusions already
covered by Q055.

For any Q055 `Program` `p` with a checked effect

```lean
p.effect [peelE, pushE] = some e
```

the new raw client is

```text
capturedClient p =
  λp. λl. λx. (λf. λy. x) (p.emit (Nat.succ)) x
```

The inner unary closure is deliberately a captured-result closure: it binds a
unary value `f`, but returns the surrounding ground seed `x` and ignores both
`f` and its ground argument `y`. The file contains two target proofs. The
first assigns the captured seed the strict bottom type `⊥ = ∀X.X` and is an
erasing control. The rigid proof instead opens a fresh constructor variable
`X` and assigns `p.emit` its ordinary finite effect scheme; it types the
closure at

```text
scheme(e) → (X → X)
```

The exact same raw supplied term is checked in both calculi:

```lean
theorem capturedOmega   : Omega.Typable (supplied (capturedClient p))
theorem capturedRigidOmega :
  SystemF [] [] (supplied (capturedClient p))
    (D → ∀X.X→X)
theorem capturedPositive : Positive.Typable (supplied (capturedClient p))
```

`capturedRigidTypable` embeds the rigid derivation into `Omega.Typable`. Thus
the requested finite rigid pair is exactly `(s,t)=(0,0)` in
`D → ∀X.H^sX→H^tX`; the bottom proof is retained only as an erased control.
The arbitrary `Program` operand is still checked at its own finite effect
scheme, even though the captured closure discards its result. Both proofs use
`Q055PushPeel.targetProgram` for that operand and direct strict-F rules for
the captured closure and supplied K/peel arguments.

## Concrete controls

```lean
capturedPush       := capturedClient (Program.var 1)
duplicated         := .bind (.var 1) (.comp (.var 0) (.var 0))
capturedDuplicated := capturedClient duplicated
```

The file proves `capturedPushBoth`, `capturedPushRigidBoth`,
`capturedDuplicatedBoth`, and `capturedDuplicatedRigidBoth`. The latter
contains a nonnormal duplicated supplied unary value before the captured
closure returns `x`; its checked effect is `(take, give) = (0, 2)`.

The source side is also explicit. `capturedSimple` derives the ordinary
`wordTy = (o→o)→(o→o)→(o→o)` typing directly from the raw syntax, and
`capturedPositive` applies the existing positive translation to that
derivation.

## Relation to the proposed induction

This is the captured-seed branch of the finite-reserve argument:

- a ground seed can be assigned `⊥` and instantiated at every required proper
  stack type;
- a unary value produced by an arbitrary checked program keeps one finite
  effect scheme;
- a closure returning a captured seed can be checked either in an erasing
  bottom interface or under a fresh rigid root; in the latter case this
  particular closure preserves its own input with pair `(0,0)`.

The existing Q055 `targetProgram` proof covers the complementary
own-argument/composition branch. The new file shows that adding a raw
captured closure around such a value preserves same-term strict-F typability.

## Remaining limit

This is not yet the full Q108 theorem. `capturedClient` restricts the
arbitrary inner unary value to Q055's `Program` grammar. It does not yet cover
an arbitrary raw simply typed term whose every lambda domain is `o` or
`o→o`, especially a higher-order lambda returned by an application and then
used at a fresh site. The next exact obligation is to reify such an own-input
or captured-result unary closure with one finite scheme before its raw
application is typed; no claim of subject expansion is used here.

## Reproduction

From `formal/`:

```text
lake build Problem5.Work.Q108UnaryReserve
lake env leanchecker Problem5.Work.Q108UnaryReserve
```

Both passed. The direct axiom audit reports:

```text
capturedOmega        : [propext, Quot.sound]
capturedPositive     : [propext, Quot.sound]
capturedDuplicatedBoth: [propext, Quot.sound]
```

No `sorryAx` is present. The inherited `Quot.sound` dependency comes from
the checked Q055 target/source translations reused by this module.
