# Q007 source-correspondence result

Status: READY_FOR_INTEGRATION for the owned module and research note.  This is
a checked partial correspondence, not a claim that the full named TLCA5
calculus has been reconstructed.

## Source scope

The primary statement is `sources/originals/TLCA5.pdf`, PDF p. 1.  It gives
the positive recursive assignment rules

```text
Gamma |- M : tau[p := mu p.tau]       Gamma |- M : mu p.tau
Gamma |- M : mu p.tau                 Gamma |- M : tau[p := mu p.tau]
```

and requires `p` to occur only positively.  The statement does not define
alpha-conversion, freshness, or a named substitution algorithm.  The polarity
equations used here are independently located in `sources/originals/URZ-LECTURE13.pdf`,
slides 9--11.  `sources/README.md` records TLCA5 p. 1 as the governing source.

## Checked declarations

All declarations are in `formal/Problem5/Work/Q007.lean`.

- `Named.Ty`, `Named.sameSign`, `Named.valid`, and `Named.Scoped` are a
  named presentation of variables, arrows, and recursive binders.
- `Named.Naming` maps a named type to `Positive.Ty` under a finite name
  context.  Its `mu` constructor enforces freshness for the surrounding
  context.  `namingScoped` proves ordinary scope; `namingSign` proves the
  polarity equations; `namingValid` and `namingValidTrue` transfer source
  validity.  The sign proof needs `env.Nodup`, which is the expected finite
  name-context invariant.
- `encode` and `mapContext` are the deterministic translation.  `namingCanonical`
  proves the translation witness from `FreshScoped`; `encodeValid` transfers
  `valid t = true` to `Positive.valid (encode env t) = true`.
- `Named.HasType` is a source-facing relation over the repository raw term,
  with named fold and unfold rules.  `ContextNaming`, `contextLookup`, and
  `contextLookupReverse` record finite open-context alignment.
- `FreshCoreTyping` is the alpha-normal fold-free source fragment.  It stores
  freshness at every source type actually used by a derivation, including
  application domains.  `freshCoreTypingToCore` forgets that invariant.
- `freshCoreToPositive` proves the one-way derivation bridge:

  ```text
  FreshCoreTyping env g M t
    -> Positive.HasType (mapContext env g) M (encode env t)
  ```

  This is quantified over arbitrary finite term contexts and terms.  It is not
  a constructor-renaming copy of `Positive.HasType`: its source derivation is
  named, its context is mapped by `encode`, and its validity comes through the
  independently proved `Naming` interface.
- `positiveFoldRule` checks that the target fold is a local reassignment of
  the same term.  It does not introduce equality under an arbitrary arrow.
- `namedFoldToPositive` combines the source bridge with target fold, but
  exposes the exact missing premise:

  ```text
  encode env (NamedSubst.unfold name body)
    = Positive.unfoldBody body'
  ```

  This premise is the capture-avoiding named-substitution/alpha-transfer that
  TLCA5 leaves implicit.  It is intentionally not asserted as a theorem.

## Validation

From the `formal/` directory on branch `codex/q007-source-correspondence`:

```sh
lake env lean Problem5/Work/Q007.lean
```

Result: `PASS` (exit code 0, no warnings).  The module is not imported into
the shared aggregate files; the integrator owns those paths.

The repository gate `python3 scripts/check.py` was also attempted.  It did not
run the research or formal checks because this host exposes Python `3.9.6`,
while the gate requires Python 3.11 or newer.  This is an environment failure,
not a Lean failure; `scripts/check_formal.py` itself passed as reported above.

## Remaining gap and next test

This contribution does not prove the reverse theorem from arbitrary
de-Bruijn `Positive.HasType` derivations to named source derivations.  That
direction needs a total fresh-name decoder for finite kind/type-variable
contexts and a proof that the decoder is inverse to `encode` on scoped types.
The fold direction additionally needs the substitution equation above.

The next independent test should prove a general capture-avoiding substitution
lemma for `encode` under `FreshScoped`, or produce a counterexample showing
that the chosen `NamedSubst` operation needs alpha-renaming before it matches
`Positive.Ty.subst`.
