# A 25-node closed separator

Let K = λr z.r and F = λg y.g (λz.g (g y)). The closed term is

```text
M₂₅ = λa.(λf.f (λr.r (a (f K)))) F
```

Count one node for each variable occurrence, application and lambda. The new client sends the result of f K through a and uses it as the argument of r. Both calls of f are still needed to type the body, although one occurs inside the other.

Write R = μX.o→X and G = R→R. Give a type G→o and f type G→G. Then f K:G, a (f K):o, and λr.r (a (f K)):G by unfolding r:R. The shared F has type G→G using one fold in its body. Thus M₂₅ has type (G→o)→G in the empty term context.

For any hypothetical Fω derivation, follow each occurrence f u from the shared binder down through the typing derivation. Under a lambda the binder index increases. Under constructor generalization the type declaration is weakened. At either application, the type of u is an independently chosen instance of the same original parameter declaration of F. Here the actual suppliers are K and a literal λr.r u. The generic body of F calls its parameter across zero and one extra lambdas. The four-case obstruction and its zero-spine case therefore exclude every type of M₂₅. The argument allows arbitrary kinds, contexts, result types and independent substitutions at both call sites.

[Size, positive typing, negative typing and strict improvement](../../../../formal/Problem5/Work/Q110Compact.lean) · [Generic obstruction](../../../../formal/Problem5/Work/Q109Separation.lean) · [Size question](../../../questions/Q110.md)

Run `lake build Problem5.Work.Q110Compact` and `lake env leanchecker Problem5.Work.Q110Compact` in `formal/`. The theorem `shorterThan28` gives one closed term with both required properties and strictly fewer than 28 nodes. This argument does not establish the least size.
