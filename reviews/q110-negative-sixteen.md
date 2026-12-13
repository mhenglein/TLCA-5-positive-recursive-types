# Review of the size-16 exclusions

Independent source review checked the selection, ordering, split
and template substitutions. The proof generator takes the negative
part of C167 and reuses C160's graph certificates. Each of the 64
batches identifies its own subjects, and the aggregate identifies the
whole list. Its `excludedAll` takes a membership proof and rules out
a positive typing. It requires no closedness assumption.

The SHA-256 comparison fixes the ordered subject list outside Lean.
It is independent of the graph metadata. The Lean result assumes
neither a graph verdict nor correctness of the scan. The separate
coverage proof must still connect the table to the structural search.

The fresh first run compiled and kernel-checked the 65 generated
modules. The audit was added during the run and executed separately
on the same artifacts. It replays Q112GraphThirteen and checks all
seven axiom sets before writing a receipt. The [reproduction script](../research/work/Q110/negative-sixteen/replay.py)
now includes that last step.
