# Capturing an external variable in a selected supplier

C115 types every positive two-head term λy a.(λx.xᵏ a) (λp.(λz.y) U), for k ≥ 1 and arbitrary U. The variable y at the end of the supplier's head path reads its declaration from the enclosing λy. Both a and y are also in scope inside U. The result concerns the whole raw term. [Claim](../../../claims/C115.md) · [General theorem](../../../../formal/Problem5/Work/Q091CapturedIteration.lean)

## Controls and repairs

1. The initial example λy.(λx.x) (λz.(λw.y) z) checks how to type the captured y from the real context. The open supplier has no typing in the empty term context. This example alone establishes no selection or two-head bound.
2. The next attempt uses λy a.(λx.x a) (λp.p ((λz.y) p)). Lean proves source positivity, selection of the operand, and a directed link. An earlier description treated y as the terminal of the entire supplier. Its head path actually ends at p. The occurrence of y lies in a side argument. Independent reconstruction counts **three** conflicts. [First two controls](../../../../formal/Problem5/Work/Q091CapturedHead.lean)
3. In λy a.(λx.x a) (λp.(λz.y) (p y)), the head path does end at the external y. Lean proves that the operand is selected and the link has distinct endpoints. An annotation covers all conflict heads by those two sites. It also proves a positive typing and a proper strict System F typing of the original. Giving x a second nested use with this same operand fails the independent positive-graph check. [Two-head control](../../../../formal/Problem5/Work/Q091CapturedTwoHead.lean)

## Generalization and independent checks

The general theorem admits arbitrary U whenever the entire term satisfies the source and two-head hypotheses. With a link, the remaining supplied binders below the operand are unselected. The local synthesis theorem checks U in its actual context with all three enclosing variables declared at ∀X.X. A term variable with that declaration can be instantiated as needed at each of its uses. The proof types the internal redex and uses the same supplier arrow at all k applications. [Synthesis invariant](../../../../formal/Problem5/Work/Q081FiniteArguments.lean)

The independent checker reconstructs the signed source graph and the literal producer graph. It tests k=1,…,8, two closed recursive controls V, and four choices of U. These include terms calling p, a and y on V. All 64 combinations require recursion, pass source positivity, and have exactly two conflicts and one directed link. Three boundary checks distinguish the two-head example, its source failure at k=2, and the earlier three-head example. These finite checks witness the hypotheses. The Lean theorem quantifies over every k ≥ 1 and U.

```sh
python3 -E -B research/work/Q091/captured/check_graphs.py
python3 scripts/check_formal.py
```

The types of y and a are free to choose here. An arbitrary enclosing context can impose a declaration on a captured variable. Extending the result to such clients is the remaining question on [#93](https://github.com/mhenglein/positive-recursive-types/issues/93).
