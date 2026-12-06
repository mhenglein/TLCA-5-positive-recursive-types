# The unreduced pair case

The literal raw program `use (num m num n)` has an Fω typing for all m,n ∈ ℕ. The input application receives one closed declaration `pairCommonTy m n`. Its variable is specialized at the left projection to serve K and at the right projection to serve peel. The public `pairCommon` types the input itself. The public `allPairs` types the whole original program. Their type quantifiers allow the finite constructor kinds of the repository's full Fω. Zero in either input is covered explicitly. [Lean source](../../../../formal/Problem5/Work/Q090NumeralTrees.lean)

A separate executable checks all 32 pairs with 0≤m,n≤6 and nᵐ≤32. It reconstructs the graph of the whole positive source term and verifies that its raw β-normal form is λa z.λ…λ.z with exactly nᵐ extra binders. These arithmetic controls are independent of the Fω proof, which never rewrites the raw subject. The higher-kinded proof applies to arbitrarily large m,n. A proof by induction on arbitrary finite numeral application trees still needs a compositional method at each internal node. [Construction](proof-outline.md) · [Tree question](../../../questions/Q090.md)

```sh
python3 -E -B research/work/Q090/numeral-trees/check_pairs.py
python3 scripts/check_formal.py
```
