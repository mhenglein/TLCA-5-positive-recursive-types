# Exact reserves for every literal word and every discarded literal word

Let w consist of push and peel calls on x. Compute (u,v) by reading calls from inside to outside. A push adds one leading lambda. A peel removes one when possible, otherwise it adds an application of the seed. The full Fω types D→∀X.HˢX→HᵗX of the literal supplied program are exactly (s,t)=(u+b,v+b) for b≥0.

Now discard exactly the same w in (λz.x)(w x). The full set of pairs is s=t and s≥u. These programs all return the original seed. Before firing the erasing redex, reduce only the operand to λ^v.x a^u. Applying the subterm bound there forces s≥u. Reducing the complete program gives s=t. The strict System F witnesses for every admissible reserve were previously established in Q055. [Lean proof of both directions](../../../../formal/Problem5/Work/Q104LiteralReserve.lean) · [Earlier witnesses and ordinary converse](../../Q055/attempt.md)

In particular for w=pᴺ(lᴺx) the erased program has least reserve N, for every natural N including zero. All share the same System F type D→B→B with B=∀X.X outside the rigid-tail family. The example shows exactly what information the common β-normal output loses. [All-size control](../../../../formal/Problem5/Work/Q055PushPeel.lean)

Run `lake build Problem5.Work.Q104LiteralReserve` and `lake env leanchecker Problem5.Work.Q104LiteralReserve` from `formal/`.
