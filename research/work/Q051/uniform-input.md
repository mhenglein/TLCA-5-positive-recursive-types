# A fixed input declaration fails on a positive graph with one conflict

Consider the closed term

```text
λf q j w. j (q f) (q (λx. j (f (λz.x)) (x w)))
```

The calls of q identify f's source type with that of the displayed λx. Both the binder x and the argument λz.x at the inner f call then lie in f's input class. Calling x on w makes that class a function class. The exact least quotient has ten classes, one conflicting producer (class 5, with input and output class 4) and one cyclic class (4). Before quotienting there are zero raw conflicts. The replay constructs this graph from named syntax and separately checks that the exact Lean term is its de Bruijn encoding.

With R=μX.o→X, take f:R→R, q:(R→R)→R, j:R→R→R and w:o. The kernel checks the positive derivation, folding λz.x to R and unfolding x to call it. Suppose a proposed translation gives x a fixed Fω declaration A and requires the incoming term λz.x to have that *same* A. In any kind context, abstracting x would give K:A→A, contrary to Q049. This obstruction applies to every proper A, including every quantified-tail package. It shows exactly where a uniform choice at this conflicting class fails.

The literal term nevertheless has a strict System F typing. For B=∀X.X, declare x at B and pass λz.x to f at B→B. The two uses of q can also specialize separately. The graph therefore refutes this **uniform-declaration proof strategy**. The full one-conflict inclusion question remains open. This is a concrete witness without a global minimum-size assertion.

Run `lake build Problem5.Work.Q051UniformInput` from `formal/` and `python3.11 -E -B research/work/Q051/uniform-input.py` from the repository root. [Kernel derivations and all-kinds obstruction](../../../formal/Problem5/Work/Q051UniformInput.lean) · [Graph and literal identity check](uniform-input.py) · [Parent graph problem](../../questions/Q045.md)
