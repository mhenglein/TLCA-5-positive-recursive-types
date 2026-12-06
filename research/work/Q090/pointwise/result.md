# Exact stack transfer for all numeral trees

Let a leaf n be the literal Church numeral. For a tree f u let its value be value(u) raised to value(f). The unreduced tree has the same two-sided declaration as the literal numeral of its value. With one arbitrary binary type constructor C, each step transfers one layer H from the right argument of C to its left. The result transfers exactly the value of the tree. Specializing H to X ↦ D→X yields the original closed declaration used for both K and peel. The whole observer has the result type D→∀X Y.X→Dⁿ→X, with n curried D arguments. [Lean proof](../../../../formal/Problem5/Work/Q090PointwiseTree.lean)

The induction uses the arbitrary-kind unary result for the operator at each application. The remaining equality concerns constructors that occur only applied to a type argument. The proof shows equality at each of those arguments using the power-tower lemma. This covers exponent zero and η-short constructors using only β-conversion. Both calls refer to the same term variable. One arbitrary raw tree is supplied once.

The kernel controls type ((2 3) 2) at height 512 and (2 (3 2)) at 64. The zero controls have heights 1 and 0. Source typability and the hereditary mixed-cycle lower bound for every value at least two are independent earlier results. The general ordinary-client proof additionally gives existence for programs outside this grammar. [Source and cycle proof](../../../../formal/Problem5/Work/Q090ShapeReduction.lean) · [General ordinary client](../../../../formal/Problem5/Work/Q102PureIteratorFamily.lean)

Reproduce from `formal/` with `lake build Problem5.Work.Q090PointwiseTree` and `lake env leanchecker Problem5.Work.Q090PointwiseTree`.
