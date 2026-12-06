# Q110 shorter-callback attempt

Status: REFUTED CANDIDATE (kernel-checked)

## Candidate

The 25-node construction can appear to save one node by removing the unused
seed binder from its callback:

```text
K  = λr.λz.r
F' = λg.g (λz.g (g z))
C  = λa.(λf.f (λr.r (a (f K)))) F'
```

With `R = μX.o→X`, the intended positive assignment is `a : R→o`,
`f : (R→R)→R`, and `F' : (R→R)→R`.  The syntax has exactly 24 nodes under
`Q039LinearExpansion.nodes`.

## Formal result

`formal/Problem5/Work/Q110Shorter.lean` defines this term and proves:

```lean
theorem size : Q039LinearExpansion.nodes witness = 24
theorem callbackNotPositive : ¬ Positive.HasType g callback t
theorem noPositive : ¬ Positive.Typable witness
```

The last theorem first strips arbitrary positive fold/unfold steps and
inverts the outer lambda/application, so it does not assume a particular
result type or empty context.  It then applies `callbackNotPositive` to the
callback typing forced by the syntax.

The callback proof uses `Q038SourceSemantics.sourceEquations`.  Its equations
contain an arrow equality which, after `arrowInj`, gives an input self-loop of
the form `Z = Z → E`; `Q038SourceSemantics.noInputLoop` closes the contradiction.
Thus this candidate is not a 24-node separator: its callback is impossible in
the positive system in every context.

## Reproduction

From the repository root:

```text
cd formal && lake env lean Problem5/Work/Q110Shorter.lean
```

This is a negative result for this optimization only.  It is not a lower bound
for all closed terms below 25 nodes.

## New 22-node candidate

The next callback reduction removes the inner call `g (g y)` rather than the
seed binder:

```text
Fshort = λg y.g (λz.g y)
M₂₂    = λa.(λf.f (λr.r (a (f I)))) Fshort
```

`Q110Shorter.shortSize` checks that `M₂₂` has 22 nodes, and
`shortPositiveTypable` plus `shortClosed` check its positive typability and
closure.  The proof uses `R = μX.o→X`, `I : R→R`, and assigns the callback the
positive type `(R→R)→(R→R)`.

This callback does not satisfy the old two-gap obstruction: Lean checks only
`Gap 1 1 shortGapBody`.  There is no `Gap 1 0` because the remaining inner
call is `g y`, not a call whose argument is another `g` call;
`shortNoZeroGap` checks this by constructor elimination.  Therefore the
existing `Q110Compact.redexSeedImpossible` theorem cannot be applied.

The unrestricted status is now settled.  The complete client typing is recorded
in `formal/Problem5/Work/Q110OneGapTarget.lean` as
`Q110OneGapTarget.shortWitnessOmega`; it gives an explicit Fω typing of `M₂₂`.
Thus the 22-node term is refuted as a separator, while `shortCallbackOmega`
in `Q110Shorter.lean` supplies its reusable callback component.

## Scope release (#112)

This candidate-specific refutation is complete.  I release this line for other
agents to reuse or extend.  It does not prove 28-node minimality, establish a
lower bound for all terms below 24 nodes, or settle other callback families.
