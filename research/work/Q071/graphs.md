# Which controls gain a no-link certificate?

**Three of the 263 requested controls gain a certificate:** Q068's two normal subjects and its nonlinear variable-argument redex. All three lose both conflicts when independently used variable heads can keep different arrows. Literal 22K, all 35 fixed observers and all 224 S/K controls still have links. A separate positive-recursive control passes only when **both** the quotient and the output-path rule change.

## Exact comparison

Each entry below sums counts over the terms in its row. A link is an ordered pair of conflict heads, counted once even when several paths witness it. “Producer paths” may take an output step only at a selected lambda producer. Both path rules include zero steps.

| Literal subjects | Terms | Full conflicts | Full links, all paths | Full links, producer paths | Relational conflicts | Relational links, all paths | Relational links, producer paths |
|---|---:|---:|---:|---:|---:|---:|---:|
| 22K | 1 | 4 | 4 | 4 | 4 | 4 | 4 |
| Q035 fixed observers | 35 | 210 | 238 | 238 | 210 | 238 | 238 |
| Q068 mutual controls | 3 | 6 | 6 | 3 | 0 | 0 | 0 |
| Ten-leaf S/K residuals | 224 | 5,008 | 6,749 | 6,740 | 5,063 | 6,490 | 6,490 |
| Supplemental identity | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| Supplemental PathFork | 1 | 4 | 2 | 2 | 3 | 1 | 0 |
| Supplemental RecursiveFork | 1 | 5 | 4 | 4 | 3 | 1 | 0 |

- **22K and the 35.** The partitions agree exactly. In Q062 numbering, 22K keeps 0→4[0], 1→4[0], 2→0[0], 2→4[1] under both path rules. Brackets give the shortest output distance from the origin's input. Each observer has six conflicts. Twenty-one observers have six links and fourteen have eight. The published exclusion of 22K from System F is consistent with the result. [22K graph](../Q062/dependencies.md) · [Published statement, p. 1](../../../sources/originals/TLCA5.pdf)
- **Mutual controls.** The original, reduct and expansion go from 23, 24 and 25 classes to 33, 36 and 37 respectively. In the original, observing `h f` and `h (λu.a)` no longer identifies f with that lambda. The head h has no lambda producer. Each term already has an independent strict System F proof. The gain is in what the graph criterion recognizes. [Terms and typings](../Q068/mutual/attempt.md)
- **S/K controls.** The quotient is strictly finer in 130 cases. The total number of classes rises from 6,688 to 7,235. Conflict counts rise in 63 cases, fall in eight and agree in 153. Both quotients have 19–27 conflicts per term. Switching quotients reduces the full-path link count in 68 cases and preserves it in 156. Restricting paths on the old quotient removes nine pairs in seven cases. On the relational quotient, the two path rules yield identical pairs and shortest distances throughout this corpus. Every case retains at least 17 links. [Exact input manifest](../../../results/sk-witnesses.jsonl)

## A control that needs both changes

Application associates to the left. In RecursiveFork, C is the body of the inner lambda.

```text
λy u d w c l n. (λx. (λp.C) (λb.d)) u

C = c (p (λh.x d)) (p (λh.λz.z d)) (p (λh.y))
      (y w) (x d) (l x) (l (λe.y)) (n w) (n (λe.w))
```

For a positive source typing take an atom o, W=μR.o→R, Y=W→W and X=o→Y. Bind y:Y, u:X, d:o, w:W, l:X→o and n:W→o. The collector c takes successive inputs o,o,o,W,Y,o,o,o,o and returns o. Inside, x:X and p:(o→Y)→o. Unfold z:W for z d, and fold λe.w to W. The full quotient contains a recursive type cycle. An independent target certificate marks just the fourth outer binder, w, at ∀X.X. Q004 replays it using only proper-type System F rules; its exported conclusion is Fω typability. Removing n and the last two collector arguments gives the simply typable PathFork.

The full quotient has 30 classes and four links under either path rule. The relational quotient has 38 classes and three conflicts, 1, 15 and 18. Its only full-path link is 15→1[1]. The input of 15 is class 3, a variable-only class with arrows (5,1) and (5,43). Following the first output reaches 1. Since 3 has no producer, the selected-producer rule permits neither step. No zero-length dependency remains. This is a positive, nonnormal example where either change alone still leaves a link.

## Computation and replay

Use one site per binder, reuse it at each occurrence, and assign fresh result sites to lambdas and applications. Each lambda records (result,binder,body); each application records (function,argument,result). In a producer class with several triples, identify all inputs and all outputs separately. Revisit all triples after each round until no merge occurs. This gives the **least** partition: each merge is forced by a producer already present, and at termination every producer is deterministic. Preserve every distinct pair at other classes. Start selection at actual functions and close under outputs of selected producers. A conflict is a selected producer with a selected input.

The executable checks the full quotient against Q004's raw-site partition and Q062's exact edges, selected classes, conflicts and full-path triples. It also checks the projection of every relational arrow to the full quotient, repeats the restricted computation with reversed triple order, and compares forward and reverse path searches. Regression examples test activation of a formerly variable-only class and two distinct output branches reaching different conflicts. JSON records expose both graphs, all link distances and the mapping from raw-site representative numbers to Q062 labels.

Run `python3.11 -E -B research/work/Q071/graph.py` from the repository root. Use `--case RecursiveFork` for the full witness or `--all` for every record. After running `lake build Problem5.Work.Q068MutualControl Problem5.Work.Q004` in `formal/`, add `--lean` to replay the positive and target derivations on literal RecursiveFork and verify the three mutual subjects by definitional equality. These are exact calculations for the listed terms. The selected-producer columns compute the relations `Need`, `ConflictAt` and `Through` in the [coordinator’s pinned no-link theorem](https://github.com/mhenglein/positive-recursive-types/blob/b4e1f5be91dd6c399abc705d8e3e29765b580728/formal/Problem5/Work/Q071ProducerEdges.lean). The graph comparisons are computational; the independent Lean replays check the literal subjects and typing controls. [Executable](graph.py) · [Issue #73](https://github.com/mhenglein/positive-recursive-types/issues/73)
