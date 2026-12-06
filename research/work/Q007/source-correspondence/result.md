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

## Substitution follow-up

The current named substitution has a concrete alpha-normality failure, not a
de Bruijn substitution failure.  In Lean:

```text
collisionBody := mu 1.(var 0)
FreshScoped [0] collisionBody
not (FreshScoped [] (NamedSubst.unfold 0 collisionBody))
not (exists a, Naming [] (NamedSubst.unfold 0 collisionBody) a)
encode [] (NamedSubst.unfold 0 collisionBody)
  = Positive.unfoldBody (encode [0] collisionBody)
```

The source body is alpha-normal under the outer binder `0`.  Unfolding copies
that body under an existing binder `1`, so the copied inner binder `1` is no
longer fresh.  The target de Bruijn term is still exactly right.  The checked
repair `collisionRepaired` renames that copied binder to `2`; it has the same
de Bruijn encoding and admits a `Naming` witness.  This proves that the full
correspondence needs a general freshening/alpha-conversion step, not a stronger
claim about the raw `NamedSubst` function.

## Validation

From the `formal/` directory on branch `codex/q007-source-correspondence`:

```sh
lake env lean Problem5/Work/Q007.lean
```

Result: `PASS` (exit code 0, no warnings).  The module is not imported into
the shared aggregate files; the integrator owns those paths.

The repository gate was run with `/opt/homebrew/bin/python3.12 scripts/check.py`.
It passed its infrastructure and repository tests (`36 tests`, Python 3.12.5);
the gate reported `INFRASTRUCTURE_ONLY` because no research experiment suite
was requested.  `scripts/check_formal.py` also passed as reported above.

## Remaining gap and next test

This contribution does not prove the reverse theorem from arbitrary
de-Bruijn `Positive.HasType` derivations to named source derivations.  That
direction needs a total fresh-name decoder for finite kind/type-variable
contexts and a proof that the decoder is inverse to `encode` on scoped types.
The fold direction additionally needs the substitution equation above.

The next independent test should prove a general capture-avoiding
`encode`/named-substitution lemma under `FreshScoped`, using a fresh-name
allocator for every inserted binder.  The collision control already rules out
the simpler claim that the existing raw named syntax remains alpha-normal
automatically.
