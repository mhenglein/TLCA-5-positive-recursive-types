# A selected open supplier in an arbitrary context

Let W=λp.(λz.y) U. Here y refers to any enclosing variable outside W, with its actual de Bruijn index. For arbitrary one-hole syntax C, raw client b and raw U, the positive two-head term C[(λx.b) W] has a closed strict System F typing whenever the marked operand is selected. This includes pending arguments on the marked redex and captured variables bound to supplied operands. [Theorem `original`](../../../../formal/Problem5/Work/Q094CapturedContext.lean)

The proof uses C090. In the presence of a link, the marked outer lambda already accounts for the only supplied lambda whose input is selected. A different enclosing lambda that consumes a pending argument therefore has an unselected input. When it consumes no argument, the target proof can give a selected input type ∀X.X. This gives a stronger statement than the original unsupplied-capture hypothesis. Every selected outer variable can use ∀X.X. Every other variable retains its actual proper declaration in the target typing under construction. The hole typing remains valid across type generalization and the original redex is replayed with its pending arguments. [Environment-indexed synthesis](../../../../formal/Problem5/Work/Q091OpenMarked.lean)

For any selected operand, `originalOfInterface` reduces the rest of the strict typing proof to constructing a package or a single caller scheme in these environments. For this W, the inner erasing redex selects the actual declaration of y. The proof types U in its actual context and specializes y at the desired result. If p is selected the supplier uses a quantified caller with a finite argument prefix. If p is unselected it uses a one-argument package. An arbitrary W can have a different head path and still needs its own interface proof. [Closed case](../../../claims/C110.md) · [Earlier captured theorem](../../../claims/C116.md)

The independent check rebuilds 112 complete positive terms with two heads and one directed link. It includes marks in function and argument positions, zero to two pending arguments, and deeper outer indices. In 24 examples U actually refers to an externally supplied variable w. Its lambda binds w to the identity, and the graph leaves that declaration unselected.

```sh
python3 -E -B research/work/Q094/captured-context/check_graphs.py
python3 scripts/check_formal.py
```
