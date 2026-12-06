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
