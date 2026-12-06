# Counting smaller terms with the literal identity and peel

For the following grammar the first positive constraint graphs occur at 24 nodes. The checked 24-node separator is one of those terms. This is a reproducible Python calculation. The unrestricted Lean bounds use separate proofs. [24-node certificate](identity.md) · [Census program](literal_census.py)

Take a closed term of the form `λx₁ … xₖ. (λf.client) (λg.callback)`, where k can be zero. Require two occurrences in the client, `f (λv.v)` and `f (λr.r u)`. Require two occurrences in the callback, `g (g v)` and `g (λz.g w)`. All four patterns can occur in any subterm, including under extra binders. The names f and g must refer to the actual marked binders. The other inputs are arbitrary in-scope terms. This grammar counts raw syntax and includes reducible terms.

| Nodes | Closed terms in the grammar | Graphs with an odd input cycle | Graphs passing the positivity test |
|---:|---:|---:|---:|
| 20 | 4 | 4 | 0 |
| 21 | 26 | 26 | 0 |
| 22 | 150 | 150 | 0 |
| 23 | 888 | 888 | 0 |
| 24 | 4,828 | 4,810 | 18 |

The client needs at least nine nodes. If the identity call occurs inside the peel payload, the peel adds five nodes around its four. Disjoint occurrences cost more. The callback needs at least three distinct applications with head g. The two outer applications accept different argument shapes. Sharing one inner application still requires three applications, four leaves and one lambda. The outer redex contributes three more nodes. The first possible total is therefore twenty.

The enumerator fills syntax-tree shapes at their actual binder depths and removes duplicates. An independent dynamic program counts the full grammar by recognition flags. The program compares these counts for every client and callback size, checks the edges and odd input parity of each reported cycle, and asks Lean to compare the named witness with the enumerated spelling. Older positive-source graph results explain the obstruction caused by an odd number of input edges. No Fω classification of the other 17 survivors at size 24 is needed for the table. Other outer redexes, suppliers and callback shapes remain outside the census. [Positive source semantics](../../../../formal/Problem5/Work/Q038SourceSemantics.lean) · [Graph construction](../../Q004/signed_graph.py)

Run `python3.12 -B research/work/Q110/compact/literal_census.py` at the repository root with the pinned Lean toolchain available.

## Can one beta contraction expose a larger member of the family?

A term of at most 23 nodes could in principle reduce directly to a larger member of the family. We tested all family members of sizes 24 through 27 whose positive constraint graph passes. The respective numbers tested were 18, 220, 1,571 and 10,285. None has a one-step beta predecessor of at most 23 nodes. This covers contraction at every subterm and does not cover multiple reductions or larger results. [Reproduction program](beta_predecessors.py)

To reverse a contraction, choose its result region and every possible group of identical copies of the argument in that region. Each transported copy must cross the surrounding binders without capturing an index. If there are k uses and the argument has w nodes, the predecessor size minus the result size is 2 + w − k(w − 1). A strict saving requires at least two uses and an argument of at least two nodes. The program includes the two-node case and checks every emitted predecessor by running its contraction forward. Run `python3.12 -B research/work/Q110/compact/beta_predecessors.py` at the repository root.
