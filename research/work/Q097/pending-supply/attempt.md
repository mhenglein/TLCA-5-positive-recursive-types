# Exposing pending arguments

For each sequence of contextual moves, Lean transports every positive typing forward and every Curry-style Fω typing back, with the kind and term contexts and result type fixed. A separate theorem gives strict System F transport. All moves allow arbitrary open operands.

The terminating function `expose` recursively moves all pending arguments inside earlier lambdas. Every syntactically supplied lambda in its output is immediately applied. The output gives an equivalent search for global separation and inclusion. For a fixed original term, transporting the actual target derivation back is required to answer its typability question. This argument applies to positive recursive types with head folds and unfolds, strict System F, and Fω at arbitrary finite kinds. The direction needed in each calculus is proved separately.

The unconditional conflict bound fails even starting in the linked two-head case. Set I=λi.i and K=λt s.s I. In the closed context below, compare the displayed expressions at the hole.

    C[•] = λy a k.(λr.(λf.a (f r) (f I)) K) •
    old  = C[((λz.y) I) I]
    new  = C[(λz.y I) I]

The independent literal graph checker finds two heads and one directed link in old, and five heads and four links in new. Both are simply typable. The two calls of f force r to share its class with I. Moving the application under λz selects the shared result and propagates new conflicts. In this counterexample the neutral y has no syntactically available lambda. The guarded proof below excludes this move because y has zero capacity.

Run `python3.12 research/work/Q097/pending-supply/check_moves.py` from the repository root. The checker also compares 2,808 other pairs, including 241 source-positive cases with two linked heads before the move. The kernel transport proofs do not depend on this computation.

## Guarded normalization settles the pending case

Move one argument only when the earlier body H can syntactically return a lambda. More precisely, `capacity H > 0`. A positive capacity produces a literal lambda class. Its output at the existing call is therefore already selected. The two graph maps preserve the other arrows and redirect the earlier lambda's result. Their composite is the identity on quotient vertices in the new graph. A conflict there maps to an old conflict, and distinct new ones have distinct images. This gives a kernel proof of the original upper bound on the number of heads.

Each move preserves syntax size and strictly increases the sum of the numbers of lambda ancestors of all nodes. That sum is at most the square of the size, so a guarded sequence terminates. In every settled term, any lambda with a pending operand is an immediate application. A neutral head can still sit under an application spine, which prevents the counterexample above from entering the sequence.

`Q097GuardedForm.explicitOfExclusion` sends any failure of #69 to a closed positive term at the same positive type, still with at most two conflicts. It has a selected literal redex with an open operand. The result uses C090 to locate the exceptional lambda and C110 to exclude closed operands. `twoHeadIffExplicit` gives both directions of the reduction, and `strictOfExplicit` gives the strict System F lifting theorem. The selected operand may contain any number of term-variable captures. Typing such operands in their actual declarations is the remaining problem in #93.

Run `python3.12 research/work/Q097/pending-supply/check_guard.py`. The program rebuilds both graphs after every guarded move. Across 1,800 closed terms it replayed 1,555 moves in 850 positive cases, including 260 linked two-head terms with indirect supplies. All final supplies were immediate. The longest test took five moves. The universal statements above come from the Lean proof.
