# Three conflicts suffice

The original term is λp t k.(λf.k (f (λx.t)) (f p) (p f)) (λg.t). The collector k makes all three calls part of the same subject. The known producer f equates the arguments of its first two calls. This gives the external p the same label as the literal λx.t. Both p and f are now selected producers, and their inputs point to each other in one step of the conflict graph.

The Lean proof reads both use sites under their literal binders. `reciprocal` holds in every producer-deterministic annotation. `principalCycle` specializes it to the least graph and proves the two endpoints distinct. `atMostThree` maps every conflict back to one of the three inner lambdas. `notAtMostTwo` follows from C087. `positive` realizes the recursive equation F = (F → T) → T and `strict` assigns an ordinary System F type to the original term. These results determine the exact minimum for closed positive terms. [Lean file](../../../../formal/Problem5/Work/Q079ThreeHeads.lean) · [Proof outline](proof-outline.md)

The independent checker reconstructs the raw binder sites, computes the least producer-only quotient, and verifies that all seven proper subsets of the calls lose the opposite pair. The complete subject gives eleven classes. Its heads are 1, 7 and 8, with the three zero-length producer links 1→8, 7→8 and 8→1. The optional Lean check proves the checker's de Bruijn term is definitionally equal to the theorem's subject.

```sh
python3 -E -B research/work/Q079/three-heads/check_graph.py --lean
python3 scripts/check_formal.py
```

The two-head one-way case remains relevant to Problem 5. A reciprocal pair by itself also occurs in strict System F, even at this minimum. [One-way proof for all closed selected operands](../../../claims/C110.md)
