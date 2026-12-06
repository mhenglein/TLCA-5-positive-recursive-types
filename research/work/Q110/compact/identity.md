# Identity gives a 24-node closed separator

Let I = λv.v. With the same F = λg y.g (λz.g (g y)), take

```text
M₂₄ = λa.(λf.f (λr.r (a (f I)))) F
```

As in the [25-node construction](result.md), put R = μX.o→X and G = R→R. Identity has type G by ordinary lambda abstraction. The type of a is G→o. The new term has positive type (G→o)→G. The client body now has 11 nodes, the lambda binding a and the binding application together have three, and F has 10. [Exact syntax and Lean proof](../../../../formal/Problem5/Work/Q110Identity.lean)

Read an arbitrary normalized shared declaration as a string of outer universals followed by A→B. Write s and t for the right-spine lengths of A and B. An input is locally rigid at the supplied peel if its terminal head belongs to the outer universal prefix. There, applying r once gives t+1≤s. An output is locally rigid at identity when its terminal head belongs to that prefix or to a binder inside B. There, returning the argument gives s≤t. This weaker bound suffices. The four cases are as follows.

| Input head | Output head | Incompatible inequalities |
|---|---|---|
| Prefix | Ambient | The zero gap gives s≤t and the peel gives t+1≤s. |
| Prefix | Prefix or inside B | Identity gives s≤t and the peel gives t+1≤s. |
| Ambient or inside A | Ambient | The zero gap gives s≤t and the one gap gives t+1≤s. |
| Ambient or inside A | Prefix or inside B | The one gap gives t+1≤s and identity gives s≤t. |

For a zero-arrow declaration, an ambient head cannot support a generic call. A bound head keeps length zero after ambient substitution. Identity has a leading lambda and cannot have that type. The proof permits any two well-kinded substitutions at the actual suppliers. The more general `redexSeedImpossible` also accepts a supplier that returns its argument under any number of extra lambdas. [Endpoint bounds](../../../../formal/Problem5/Work/Q109TelescopeObstruction.lean) · [Zero-arrow case](../../../../formal/Problem5/Work/Q109Separation.lean) · [Actual call extraction](../../../../formal/Problem5/Work/Q110Compact.lean)

Run `lake build Problem5.Work.Q110Identity` and `lake env leanchecker Problem5.Work.Q110Identity` from `formal/`. The conclusion `separatorAt24` includes closure, size, positive typability and unrestricted Fω non-typability for the same term.
