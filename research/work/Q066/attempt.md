# Attempt

Date / author / session: 2026-12-05 / Codex (`q066-normal-projection`)
Approach ID (`Axxx`): Q066 normal projection control
Base commit: `de534a9`
Status: completed

## Exact question

For a closed beta-normal operator `H`, can a target Fω typing always choose one
closed projection as its argument, while ensuring that the projection cannot
produce the generic identity type `P`? The result is intended as a control for
the obstruction route, not as a separator.

## Assumptions and definitions

Let

```text
P       = forall X:*. X -> X
reserve 0 = P
reserve (n+1) = forall X:*. X -> rename(+1, reserve n)
W n     = projection n
```

`projection 0` is the identity and `projection (n+1)` adds one unused lambda.
Thus `W n` has `n` vacuous argument slots before the identity. Every slot is
universally quantified at its point of use. `maxSpine` is the largest neutral
application spine in a term, including the root spine; it is a finite syntax
measure.

The formal construction assigns `reserve n` to every bound variable. A neutral
head consumes one reserve slot per application. For a normal term `m`, the
certificate target is `reserve (n - headArity m)`; lambda terms use an
existential arrow result. The theorem is parameterized by arbitrary finite
constructor-kind context `d` and term depth, so the closed case is a
specialization rather than a rank-bounded argument.

## Method

`formal/Problem5/Work/Q066NormalProjection.lean` defines:

- `reserve`, `projection`, `projectionTyping`, `projectionScope`;
- `Built`, a single inductive certificate for variables, lambdas, and consuming
  applications;
- `buildNormal` and `buildNeutral`, a mutual structural construction over the
  syntax of a normal term;
- `builtTyping` and `builtProper`, replaying certificates through the repository
  `SystemF` rules;
- `normalOperatorAccepts`, which gives every closed normal lambda an accepted
  `projection n` input whenever `n` bounds its finite spine;
- `closedNormalOperatorAccepts`, which first proves that a closed normal term
  is a lambda;
- `projectionNotPSystemF`, which excludes `projection n : P` for `n >= 1` using
  `Q020Spine.leadingLambdaBoundAt` and the constructor-normal target `P`.

The exact check was:

```sh
cd formal
lake build Problem5.Work.Q066NormalProjection
```

Result: `PASS` on Lean 4.33.1 / Lake. The build completed all 39 jobs.

## Result and evidence

`PASS` for the control theorem:

```lean
closedNormalOperatorAccepts
  (m : Term) (sc : InScope 0 m) (hn : Normal m)
  (n : Nat) (bound : maxSpine m ≤ n) :
  ∃ t, Proper [] t ∧
    SystemF [] [] m (.arr (reserve n) t) ∧
    SystemF [] [] (.app m (projection n)) t
```

`PASS` for the generic-type exclusion:

```lean
projectionNotPSystemF {n : Nat} (large : 1 ≤ n) :
  ¬SystemF [] [] (projection n) pTy
```

The construction is independent of any positive premise and does not bound
constructor kinds. It shows that every closed beta-normal candidate operator
has at least one accepted closed input that fails the generic `P` test. This
supports the vacuous-padding route and rules out forcing `P` solely by choosing
a normal operator.

## Limits

This does not prove that the accepted `reserve n` input is the only accepted
input, nor that every target typing can be transformed to this declaration. It
does not cover nonnormal operators, arbitrary redexes, or the full all-input
obstruction required for a separator. The result also does not prove positive
typability of `H`; it only supplies an Fω typing for a closed beta-normal raw
operator under the stated scope and spine hypotheses.

The theorem states `n >= 1` for the `P` exclusion; the requested `n >= 2`
control follows immediately. `n = 0` is intentionally left as the identity
case, where `projection 0` is `P`-typable.

## Next question

Can the same reserve construction be extended across a controlled nonnormal
operator, or can an explicit nonnormal positive operator reject every reserve
input while preserving a positive source typing? Any such extension must track
the redex argument's independently typed result rather than use the normal
spine certificate directly.
