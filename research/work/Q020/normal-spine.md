# Q020 normal-spine bound

## Checked statement

`formal/Problem5/Work/Q020Spine.lean` imports Q015's checked `lambdaView` and
proves that every term typed at a supplied constructor-β-normal
type `A` has no more leading term lambdas than the arrows on `A`'s right
spine:

```lean
leadingLambdaBoundAt h normal
```

The stronger theorem `leadingLambdaBound` accepts `Conv a n` and a normal form
`n`, so it does not assume or prove that every type has a normal form.

## Proof route

`BetaNormal` is structural: applications are normal only when their function
is not syntactically a constructor abstraction, and all children are normal.
`normalParEq` and `normalStarEq` show that a parallel or reflexive-transitive
constructor reduction from a normal type is reflexive. Combined with Q006's
`convJoin`, this yields `normalArrView` and `normalAllView`: a convertible
arrow/universal view has the same outer constructor in the supplied normal
type, with a convertible normal codomain/body.

`viewBound` strips universal views and uses one arrow per leading lambda. Its
all case recurses under the lifted environment and arbitrary binder kind. Its
arrow case invokes the structural induction hypothesis on the body. Variables,
applications and constructor-neutral tails have zero leading lambdas.

## Q015 integration

This branch is rebased onto Q015 commit
`e3946b1634292afd2081e5418268af8acf5aeeac` and imports
`Problem5.Work.Q015Reduction` directly. The theorem therefore uses the actual
checked `LambdaView` and `lambdaView`, with no duplicate declaration or
conditional argument.

## Checks

From `formal/` with Lean `v4.33.1`:

```text
lake build Problem5.Work.Q006Confluence
lake env lean Problem5/Work/Q020Spine.lean
```

Both pass. Full repository checks and the pinned handoff remain to be run after
the final commit.
