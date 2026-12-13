# Restricted search review

The quantifier is over closed competitors only. The proof does not assume
that every closed term has the structural properties. The application
case resets both child depths to k. The lambda case increases k and
preserves the exact closed term. A variable body would contradict C166.
The scan traverses the proved bounds in decreasing k and increasing i.
Its totals count entries, so the recurrence and independent set comparison
provide separate computational checks.

The redex filter distinguishes an open operand erased under a local
binder from an independently typable closed operand. The alias lemma
does not require a single use. Restricting the source environment before
contraction proves closure, even if the original positive witness used
an arbitrary context. The Boolean controls include all three cuts and
a retained open erasure.

In formal, with LEAN_NUM_THREADS=1, Lean 4.33.1 built the two modules
from a clean dependency directory. Both pinned kernel replays passed.

```sh
lake build Problem5.Work.Q110SixteenCuts
lake env leanchecker Problem5.Work.Q110Sixteen
lake env leanchecker Problem5.Work.Q110SixteenCuts
```

The five proof declarations report propext, Classical.choice and
Quot.sound. The controls use propext. No graph classification or
numeric count is part of the formal claim.

[Statement](../research/claims/C167.md) · [Evidence](../research/work/Q110/sixteen/attempt.md)
