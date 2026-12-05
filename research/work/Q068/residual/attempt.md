# A nonlinear two-conflict residual

## Result

The closed subject

```text
M = λa b. (λx. x (x (x a))) (λu v. u)
```

is positive-recursive, nonnormal, and has exactly two distinct conflicts in
both Q071 quotient refinements. The redex binder `x` occurs three times, and
its argument is the non-variable term `λu v.u` (the literal K).

This is a linked two-conflict control, not a separator. The kernel checks a
strict System F typing of the identical raw subject. It is useful because the
link survives the producer-relational quotient and the selected-producer path
restriction, while the target typing relies on repeated independent
instantiation of one polymorphic declaration.

## Exact graph output

The Q071 worker was read through commit `820c990` (`codex/q071-relational-graph`)
and its `graph.py` was compared against the independent replay in `check.py`.
From the repository root:

```text
python3.11 -E -B research/work/Q068/residual/check.py
```

prints the following relevant data:

```text
source: positive_recursive
redexes: 1
max_bound_use: 3
full:       7 classes, conflicts [1, 2], links [[2, 1, 0]], producer_links [[2, 1, 0]]
relational: 7 classes, conflicts [5, 6], links [[5, 6, 0]], producer_links [[5, 6, 0]]
```

The full labels use Q004 canonical numbering. The relational labels preserve
the finer raw-site representatives. In both rows the surviving link has zero
output steps: the first conflict's selected input is the second conflict head.

The de Bruijn subject checked by the script and Lean is:

```text
(.lam (.lam (.app
  (.lam (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 2)))))
  (.lam (.lam (.var 1))))))
```

## Positive and target certificates

`formal/Problem5/Work/Q068Residual.lean` proves:

- `sourcePositive`: a positive recursive typing generated from the full source
  equation certificate;
- `targetSystemF`: an explicit `Q043ConsumerSets.SystemF [] []` derivation;
- `targetTyping`: its embedded strict-system typing of `M` at
  `P → P → P → P → P → P`, with `P = ∀X.X→X`;
- `targetTypable`: the corresponding Fω existential judgment.

For the target proof, bind `a` and `b` at `P`, and bind the redex variable `x`
at `K₀ = ∀X Y.X→Y→X`. Its three calls instantiate `x` at `P`, `P→P`, and
`P→(P→P)`. The three results therefore have types `P→P`,
`P→(P→P)`, and `P→P→P→P`. The K argument has `K₀` by its ordinary
polymorphic derivation.

Checks from `formal/`:

```text
lake build Problem5.Work.Q068Residual
lake env leanchecker Problem5.Work.Q068Residual
```

Both pass with Lean 4.33.1. The Lean module also preserves the generated
positive μ-type certificate instead of relying on a β-reduced subject.

## Interpretation and next question

The link alone does not force an Fω failure. This example isolates the
remaining obligation: a separating two-conflict term must block the
polymorphic K-style declaration that can independently realize the successive
calls. A useful next search should retain exactly two linked conflicts while
rejecting this `K₀` instantiation pattern, rather than merely preserving a
link.
