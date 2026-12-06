# A graph route for any closed supplier with a selected terminal binder

**Completed 6 December 2026.** Coordinator on [issue #87](https://github.com/mhenglein/positive-recursive-types/issues/87), base `7d0e2a4e4fc5c167e65dc9d8a78c7f72d420cf78`. [Outline](proof-outline.md)

## Result

Given the literal frame at position j on a supplier's function/body path, if its binder is the vertex of the terminal variable, `atFrame` constructs the j-step route the existing client proof requires. This applies to every labeled operand obtained from the original positive term after removing its outer redex's producer. The graph lemma uses neither closure of the operand nor the two-head bound.

The stack records real application edges. When a lambda has a pending argument, determinism makes its body equal to the output of that very application. When it has none, the lambda gives a step from the current graph head to the next. At position j, every admissible selection that selects the lambda also selects the terminal variable. This follows down each function and body without reducing the supplier. Together with the binder equality it proves the required first-input condition.

For a closed operand in a positive two-head term, `originalOfScheme` now needs only a uniform strict scheme at the binder index calculated by `binding`. It handles the no-link case itself. The uniform scheme is an explicit premise in the linked case. [Proof](../../../../formal/Problem5/Work/Q085MixedRoute.lean) · [Selection theorem](../../../claims/C104.md)

From `formal/` run `lake build Problem5.Work.Q085MixedRoute` and `lake env leanchecker Problem5.Work.Q085MixedRoute`. The independent mixed-spine examples are in `research/work/Q084/supplier-spine/controls.py`. The typing worker owns the proof of the remaining scheme premise.
