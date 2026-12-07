# Q112 shorter-separator attempt: captured callback

Status: REFUTED CANDIDATE (kernel-checked)

## Candidate

This line removes the client-side observer and lets the callback capture the
outer `a` directly:

```text
Fcap = λg y.g (λz.g (λw.λv.a))
M₂₂  = λa.(λf.f (λr.r (f (λx.a)))) Fcap
```

The raw syntax is closed and has exactly 22 nodes.  It is outside the earlier
literal two-gap census because the innermost argument ends in the captured
`a`, rather than in a literal supplied operator.

## Formal result

`formal/Problem5/Work/Q112Shorter.lean` defines the exact de Bruijn term as
`capturedWitness` and proves:

```lean
theorem capturedSize : Q039LinearExpansion.nodes capturedWitness = 22
theorem capturedPositive : Positive.HasType [] capturedWitness (.arr R R)
theorem capturedClosed : Q001Basis.InScope 0 capturedWitness
theorem capturedCallbackOmega :
  Omega.HasType [] [omegaO] capturedCallback omegaK
theorem capturedClientOmega :
  Omega.HasType [] [omegaK, omegaO] capturedClientBody omegaQ
theorem capturedOmega : Omega.Typable capturedWitness
```

The source proof uses `R = μX.o→X`.  For the unrestricted proof, let
`O = ∀X.X`, `A = O→O`, `Q = O→A`, and
`G = ∀X.(Q→A)→A`.  The outer captured variable has type `O`; both the seed
`λx.a` and the peel `λr.r (f (λx.a))` can inhabit `G`, while each callback
call instantiates `g : G` at the required argument.  The `Omega.HasType`
derivations are explicit and use only the kernel rules.

## Reproduction

From the repository root:

```text
cd formal && lake env lean Problem5/Work/Q112Shorter.lean
```

This proves that the 22-node term is not a separator: it is positive, closed,
and unrestricted-Fω typable.  It is not a lower bound for all terms below 24,
and it does not rule out a different 22- or 23-node callback family.

## Scope release (#112)

I release this captured-variable line for reuse by other agents.  The next
distinct route should change the callback/client shape rather than treating
this exact raw term as an unresolved candidate.
