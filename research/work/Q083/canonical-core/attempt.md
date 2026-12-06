# Two links in the canonical projection term

**Completed 6 December 2026.** Coordinator on [issue #85](https://github.com/mhenglein/positive-recursive-types/issues/85), starting at `babbf5301b130bea353fe04d0188a2ef0b2c7f57`. [Initial outline](proof-outline.md) · [Statement and scope](../../../claims/C102.md)

## Exact question and result

After supplying K, the canonical term M discards its first identity argument and reduces to F = h I … I. Can all links in a separating M be explained by the discarded wrapper? Lean proves that a second link must have two distinct endpoints outside the outer lambda and K. It also constructs a proper strict System F typing of M whenever every link touches that pair.

## Proof

1. Assign four labels to syntax sites. Give separate labels to the outer lambda, K's first lambda and K's second lambda. Give all other sites the fourth label. The arrow relation on these four labels is functional. Verify binder lookup for arbitrary closed h, then factor this assignment through the least graph. The discarded I may share the fourth label.
2. In M's own graph, the two actual calls of k use the two arrow pairs fixed by K's lambdas. K's body returns its first binder. This makes the result of (k h) I and h's result the same vertex. Retain the annotation of h and the n later identity arguments, restricting producers to the fourth label. Selection still includes the original calls, so copying a link back preserves each of its steps.
3. If F has no Fω typing, every realized annotation of it needs a link between distinct conflicts. The positive derivation of M realizes all arrows used for this step. The earlier fixed-input expansion gives the implication from exclusion of M to exclusion of F. Independently, the outer lambda links to K by a length-zero path from its input. The four labels prove the two links are vertex-disjoint.
4. In the other direction, no link off the two designated endpoints means the restricted annotation of F has no link. The earlier graph construction gives a strict System F derivation. Insert (k h) I at the head and replay each original application, generalization and instantiation. Type the literal K at ∀A.A→(∀X.X→X)→A. This constructs the strict derivation of M at the same type.
5. The fixed-identity theorem already concentrates the full question into h I. Build the positive derivation of the wrapper with n = 1, and use subject reduction in Fω to transport any putative typing back to h I. This retains the normality, simple typing and one-use facts about h. [Formal proof](../../../../formal/Problem5/Work/Q083CanonicalCore.lean) · [Fixed-identity theorem](../../../../formal/Problem5/Work/Q031FixedObserver.lean)

## Reproduction

From the root run `python3 -E -B research/work/Q083/canonical-core/controls.py`. From `formal/` run `lake build Problem5.Work.Q083CanonicalCore` and `lake env leanchecker Problem5.Work.Q083CanonicalCore`. The complete inventory is checked by `python3 scripts/check_formal.py`.

The graph control compares literal partitions and recomputes directed paths in forward and reverse order. For the twelve heads λx₁…xₖ s.s (x₁ I)…(xₖ I) with n = 0, k from 1 to 12, there are k+3 conflicts and 2k+3 links. Every link touches the two designated vertices. With n = 1 and h = I the graph has both links and the source already has a simple typing. The positive-recursive numeral control with h = λz.z 2 2 K has eight conflicts. These are finite checks, independent of the unbounded Lean proofs.

## Next question

For the one-identity representation, determine whether the surviving interior graph forces incompatible Fω types at the actual marked binder. A surviving link alone also occurs in simply typable terms.
