# Q035 literal schemes

## Checked first residual: S17-01

The first residual operand from the pinned size-17 list is

```text
V = λz a b. z (λc. c (c b)) (λp q. p) a
```

in de Bruijn syntax:

```json
["lam",["lam",["lam",["app",
  ["app",["app",2,["lam",["app",0,["app",0,1]]]],
    ["lam",["lam",1]]],1]]]]
```

The literal subject is `L V`, where `L = λk.k I` and `I = λx.x`.  The
kernel-checked proof is `subjectFomega` in
`formal/Problem5/Work/Q035SchemeTyping.lean`; it types the original redex
without reducing it.

## Scheme assignment

Use the closed Curry System F schemes

```text
I : ∀X. X → X
K : ∀X Y. X → Y → X
```

Let `B = ∀X.X→X`, the principal identity scheme used as a closed proper
base type.  In the body of the first argument, bind `c : K` and `b : B`.
Each occurrence of `c` is instantiated independently at `B,B` or at
`B→B,B`:

```text
c (c b) : B → B → B
λc. c (c b) : K → B → B → B
```

The second supplied argument is literal `K`, and the outer `z` binder is
given the polymorphic identity scheme `B`.  Instantiate `z` at the type of
the first supplied argument, then apply the literal `K` and the outer `a`.
The resulting body has type `B→B`; abstracting `a` and `b` gives

```text
V : B → B → B → B → B
L V : B → B → B → B
```

The Lean file spells out every `HasType.inst`, `HasType.app`, and lambda
introduction.  No signed-graph rejection is used as a target conclusion.

## Limits

This is one reusable scheme class, not yet a proof for all 35 S17 residuals.
The remaining IDs and raw syntax are pinned by the coordinator in
`research/work/Q035/inputs.py` at commit `a4df351`.  Extend this file with
additional independently checked ordinary schemes or explicit derivations;
failed synthesis must remain an open target case.
