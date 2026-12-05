# 22K has an acyclic conflict dependency graph

**Literal 22K has four conflict classes and four dependency pairs. Its longest dependency chain has two edges.** Thus acyclicity, even with finite levels decreasing at every conflicting input, is insufficient for a general System F typing theorem. This conclusion uses the published System F exclusion for the literal term. The one-conflict theorem and the Fω typing of 22K are compatible with the result. [Published control, p. 1](../../../sources/originals/TLCA5.pdf) · [Term and Fω typing](../../../formal/Problem5/Work/Q010.lean)

Compute the least quotient of the source arrow equations. Select every function class and close under outputs of selected lambda producers. A conflict is a selected producer whose input is selected. For two conflicts r and q, record r→q[d] when q is reachable from the input of r by d output edges in the **full quotient**, using the shortest such path. Zero is allowed. Dependency-chain lengths count pairs, independently of d. [Selection](../Q043/graph_test.py) · [Full output relation](../../../formal/Problem5/Work/Q062LowLabels.lean)

## Literal 22K

The term is (2 2) K, with 2 = λs x.s (s x) and K = λx z.x. In Q004's class numbering the root is 4. The six graph entries, in order, are (4,4), (4,4), (0,1), (5,3), (3,3), and an atom. Each pair gives the input class first. Classes 0 and 1 are distinct in the least equation quotient. Classes 0 through 4 are selected and produced.

| Conflict r | Orbit from its input, stopping before repetition | All q[d] |
|---|---|---|
| 0 | 4, 3 | 4[0] |
| 1 | 4, 3 | 4[0] |
| 2 | 0, 4, 3 | 0[0], 4[1] |
| 4 | 3 | none |

The full graph has an output self-loop at 3. The conflict relation has the chain 2→0→4 and no cycle. Levels (2,2,3,0,1,0) in class order satisfy every output inequality level(parent) ≥ level(output) and every conflict inequality level(r) > level(input).

## Other positive controls

| Literal input | Classes | Conflicts | Pairs | Longest chain or cycle |
|---|---:|---:|---:|---|
| Q045 OutsideCycle / OnCycle | 17 / 24 | 1 each | 0 each | isolated 9 in both |
| Q051 UniformInput | 10 | 1 | 0 | isolated 5 |
| MutualProducers below | 23 | 2 | 2 | cycle 6→11→6 |
| ((2 2) 2) K | 7 | 5 | 8 | 2→0→4→3 |
| Q012's 17-leaf S/K expansion | 44 | 38 | 81 | 2→0→9→13, acyclic |
| Q035's 35 fixed-observer cases | 9 each | 6 each | 6 in 21 cases, 8 in 14 | exactly 4 edges in every case, all acyclic |

For ((2 2) 2) K the complete pairs are 0→3[1], 0→4[0], 1→3[1], 1→4[0], 2→0[0], 2→3[2], 2→4[1], 4→3[0]. For left-associated strings of k twos applied to K, k=1 through 8, the longest chains have lengths 1 through 8 respectively. This is a bounded test. The independent 17-leaf control reduces to 22K. Transferring System F exclusion to that expansion also uses System F subject reduction. All 35 fixed-observer cases have existing literal System F proofs. [Q045 terms](../Q045/attempt.md) · [Q051 term](../Q051/uniform-input.md) · [S/K control](../Q012/round-three/sk-numeral-control.md) · [Q035 proofs](../../claims/C044.md)

MutualProducers is the closed term λf g t h j k a. k (h f) (h (λu.a)) (j g) (j (λu.a)) (j (t a)) (f t) (g f). Its only pairs are 6→11[1] and 11→6[0]. The first path starts at class 5, which has no lambda producer. Restricting output steps to producers loses the cycle. For an ordinary positive derivation choose an atom P, A=μX.(P→(X→P))→P, B=A→P and T=P→B. Bind f:A, g:B, t:T, h:A→P, j:B→P, a:P, and k with seven P inputs and result P. Fold the first constant lambda to A, type the second at B, and unfold f at f t.

## Replay and limits

From the repository root run `python3.11 -E -B research/work/Q062/dependencies.py`. Add `--case SK17` for every pair and output distance on that term, or `--all` for all 49 labeled rows (Left2 repeats 22K). Every row passes Q004's positive parity check. The script cross-checks all distances by reverse breadth-first search from each conflict. A separate Lean equality check matched the 22K, SK17 and UniformInput syntax to their repository definitions. The finite data concern the least quotient of these literal subjects; a different source assignment can identify additional classes. [Executable](dependencies.py) · [Source quotient](../Q004/signed_graph.py) · [Issue #67](https://github.com/mhenglein/positive-recursive-types/issues/67)
