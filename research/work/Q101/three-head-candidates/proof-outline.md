# Q101 three-head candidates

## Exact target

Construct a closed pure lambda term with exactly three least producer-conflict
heads, a positive recursive typing, and no strict Curry System F typing. The
sharpest route is a beta-expansion or aliasing of the published `(2 2) K`:
subject reduction would transfer any strict-F typing to `(2 2) K`, so strict-F
exclusion follows from the published theorem if the expanded term is positive.
The source conflict count must be computed on the whole original term, not on
the reduced endpoint or an abstract annotation.

## Route

1. Reconstruct the literal published term and its Q071 least graph, recording
   the four conflict heads and their raw producer sites.
2. Enumerate capture-avoiding unused-variable beta-expansions and simple alias
   expansions at every raw site. Keep only closed source-positive terms with
   exactly three conflicts, then independently replay the source status and
   reduction to `(2 2) K`.
3. If a candidate survives, expose the literal de Bruijn term and reduction in
   `Q101Witness*.lean`, prove positivity, exact `AtMostThree` plus one witness
   for the lower bound, and state strict-F exclusion with the published
   exclusion and subject reduction as explicit premises.
4. If all tested expansion classes preserve four conflicts or lose positivity,
   record the exact obstruction and limits. This does not prove that no
   three-head witness exists.

## Evidence boundary

The Q071 graph is an independent source-control calculation. A finite search
is UNKNOWN for the quantified problem. Strict-F exclusion must not be inferred
from a missing finite derivation; only beta-reduction to the published term
plus the published subject-reduction premise transfers exclusion.

## Validation

Use Python 3.12 for controls, focused Lake/leanchecker checks for any Lean
candidate, `git diff --check`, and `scripts/reproduce.py` where applicable.

## Current checkpoint

The capture-safe de Bruijn search in `debruijn_expansions.py` found no
three-conflict positive row through three inverse-beta expansion layers.  All
positive one-step rows have five conflicts; all positive rows at depths two
and three have at least five, with the dominant counts six and seven.  The
direct `(λq. q q) TWO` alias reduces to 22K but is excluded by a kernel proof
from the source equations (`Q101WitnessAlias.lean`).  These are bounded
controls and a local obstruction, not a universal no-three-head theorem.
