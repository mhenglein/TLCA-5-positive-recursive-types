# Q023 weak constructor normalization

## Checked API

`formal/Problem5/Work/Q023Normalization.lean` imports Q020, Q015, and Q006.
The main declarations are:

```lean
Weak : Omega.Ty → Prop
Red : Omega.Kind → Omega.Ty → Prop
fundamental
normalizeKind
uniformLeadingLambdaBound
```

The normal-form predicate is Q020's `BetaNormal`. The normal-form witness is
related to the source by arbitrary `Omega.Conv`, so the theorem is directly
usable by Q025's normal representative and kind-preservation proof.

## Proof outline

1. `normalRename` and `convRename` transport normality and conversion through
   constructor renaming. `weakRename` transports the weak-normalization
   witness.
2. `Neutral` contains variables and applications whose function is neutral and
   whose argument is weakly normalizing. `neutralNormalize` constructs a normal
   head-neutral application; `neutralRed` proves that every neutral type is
   reducible at every kind.
3. `redRename` and `redConv` provide the two closure properties required by the
   arrow-kind reducibility clause. The latter uses conversion symmetry in the
   normal-form witness.
4. `fundamental` is induction on `Omega.HasKind`. In the abstraction branch,
   `realizesLift` handles the fresh kind binder, while `pushSub` handles a
   renamed argument. `instantiateAbsSub` identifies the resulting application
   with the constructor β-redex.
5. `normalizeKind` maps every variable to itself. The fundamental theorem gives
   `Red k (t.subst Ty.var)`; `Q006.tyIdentity` reduces this to `Red k t`, and
   `redWeak` extracts the normal witness.
6. `uniformLeadingLambdaBound` chooses `arrowSpine n` for the witness from
   `normalizeKind` and applies Q020's `leadingLambdaBound` to every term typed
   at the fixed type.

## Formal boundaries

The result is an existence theorem, not strong normalization. It does not
assert that every reduction sequence terminates. It also does not return a
kinding derivation for `n`; Q025 proves the required kind preservation from
Q006 confluence at its selected normal representative.

## Verification target

Run from `formal/` with the repository's pinned Lean toolchain:

```text
lake env lean Problem5/Work/Q023Normalization.lean
lake build Problem5.Work.Q023Normalization
python3.11 scripts/check_formal.py
python3.11 scripts/check.py
```
