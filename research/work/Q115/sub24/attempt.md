# Q112 sub-24 search: bare-variable supplier replacements

Status: CHECKED NEGATIVE (three constructive routes rejected)

## Exact question

Can the 24-node witness be shortened by replacing its two-node identity
supplier with one of the variables already in scope, while keeping the same
two-gap callback?

## Candidates

The common shape is

```text
λa.(λf.f (λr.r (a (f s))))
    (λg y.g (λz.g (g y)))
```

where `s` is one of the variables in the peel lambda. The three bare choices
are `r`, `f`, and `a`.

The `r` choice is the existing 23-node `Q114ReusedBinder.candidate`, already
excluded by its `ReusesBinder` theorem. This branch checks the two remaining
bare-variable subjects:

```text
seed f: λa.(λf.f (λr.r (a (f f))))
          (λg y.g (λz.g (g y)))

seed a: λa.(λf.f (λr.r (a (f a))))
          (λg y.g (λz.g (g y)))
```

They are `witnessF` and `witnessA` in
`formal/Problem5/Work/Q115Sub24Candidate.lean`. Both have exactly 23 raw
nodes (`sizeF` and `sizeA`).

I also tested the shorter callback

```text
λg.g (λz.g z)
```

which would save three nodes in the 24-node client if it were source-positive.
Its two occurrences of `g` force the same denotation for `g` and its argument
lambda, so applying `g` requires `U = arrow U V`. The theorem
`simpleCallbackNoPositive` checks this directly from `sourceEquations` and
`noInputLoop`.

## Formal result

```lean
theorem noPositiveF : ¬ Positive.Typable witnessF
theorem noPositiveA : ¬ Positive.Typable witnessA
```

Both proofs use `Q038SourceSemantics.sourceEquations` and the kernel theorem
`Q038SourceSemantics.noInputLoop`. The `f` proof factors out a reusable
`SelfCall` traversal: any literal `x x` occurrence yields a denotational
equation `X = arrow X T`. For the `a` proof, explicit equation extraction
from the client and callback yields the same loop after `arrowInj`; the key
chain is the equality of the two callback specializations followed by the
`a (f a)` and `g (g y)` equations.

Reproduce with:

```text
cd formal && lake env lean Problem5/Work/Q115Sub24Candidate.lean
```

## Limits

These are source-system exclusions, not a universal lower bound below 24.
They only cover this common 23-node skeleton and the three bare supplier
choices. They do not rule out a different client/callback shape or a larger
argument subtree with a compensating reduction elsewhere. The terms are not
separator candidates because they fail `Positive.Typable`.

## Next route

Search the remaining 23-node patterns where the supplier is a one-node lambda
or where the callback changes shape, then require both positive typing and a
checked unrestricted-Fω obstruction before promoting any witness.
