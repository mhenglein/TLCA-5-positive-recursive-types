# Preliminary result

For each sequence of contextual moves, Lean transports every positive typing forward and every Curry-style Fω typing back, with the kind and term contexts and result type fixed. A separate theorem gives strict System F transport. All moves allow arbitrary open operands.

The unconditional conflict bound fails even starting in the linked two-head case. Set I=λi.i and K=λt s.s I. In the closed context below, compare the displayed expressions at the hole.

    C[•] = λy a k.(λr.(λf.a (f r) (f I)) K) •
    old  = C[((λz.y) I) I]
    new  = C[(λz.y I) I]

The independent literal graph checker finds two heads and one directed link in old, and five heads and four links in new. Both are simply typable. The two calls of f force r to share its class with I. Moving the application under λz selects the shared result and propagates new conflicts. In this counterexample the neutral y has no syntactically available lambda. A restricted move that advances toward an available lambda remains possible.

Run `python3.12 research/work/Q097/pending-supply/check_moves.py` from the repository root. The checker also compares 2,808 other pairs, including 241 source-positive cases with two linked heads before the move. The kernel transport proofs do not depend on this computation.
