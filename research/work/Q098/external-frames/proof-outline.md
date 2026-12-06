# Sharing an open operand with zero or one selected unmatched inputs

The function/body traversal of W ignores side arguments when counting unmatched lambdas. Type every side argument in its actual environment using Q081FiniteArguments. Matched lambda binders are unselected by the unique supplied-site theorem, so they can take any incoming argument type.

For zero selected unmatched inputs, generalize the residual result type and build one package. After a single selected unmatched input, allow each selected actual declaration to be either bottom or a sufficiently long prefix of one residual type R. The terminal can then consume its entire pending list. Before that input, use ordinary prefix slots. At the selected lambda introduce a caller with a fresh residual R. All other declarations recover their real types and indices. Recover the caller route from selection of that slot in the pruned graph.

Use Q094CapturedContext.originalOfInterface to give the whole two-head term a strict typing. The one-input hypothesis counts literal unmatched positions, so two equal heads at different positions must still count twice. Check examples where the head captures an outer variable and there are zero, one and more than one selected input.
