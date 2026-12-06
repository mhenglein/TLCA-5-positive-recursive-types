# Uniform solutions of finite folded-type equations

**Completed 6 December 2026.** Coordinator on [issue #89](https://github.com/mhenglein/positive-recursive-types/issues/89), base `e8ac3cd94fa84a010d70a9333f630771c1a4e36d`. [Outline](proof-outline.md) · [Claim C106](../../../claims/C106.md)

## Exact question

For a finite source certificate, which graphs of the actual fold operations permit a uniform arrow-preserving target type assignment? Here proper target types are constructors of kind *. They may contain quantification at any finite kind. Equality in the proposed uniform assignment is full Fω constructor β-conversion. The separate term-level conclusion is a sufficient strict System F translation.

## Proof

1. Interpret every unlisted μ head as B = ∀X.X. Among listed bodies, call a body active when its single unfolding is an arrow or a chain of listed top-level μ aliases leads to one. Alias successors are unique. Rotate a cycle through its alias edges along that finite activity witness. It yields a cycle at an arrow-headed body. Thus absence of a guarded cycle makes the active graph acyclic.
2. Rank an active body by the number of entries in the finite active list reachable from it, counting itself. Successors reach only a subset. They cannot reach the starting body without a cycle. The strict decrease still holds with duplicate entries.
3. Start the finite image table at B. Replace each active μ by the interpretation of its unfolding at the previous depth and preserve arrows. At any depth larger than its rank, a body's value is stable for the next step. At one plus the length of the active list, every active equation holds. An inactive folded body is an atom or an alias to an inactive body after one unfolding. Both sides of its equation are B.
4. Apply structural induction to the original marked source derivation. Folds use the equations. An unfold either uses an equation too or instantiates B to the required proper type. Variables, lambdas and applications use the strict System F rules, keeping the subject unchanged.
5. Conversely, normalize the proper images of any proposed uniform Fω assignment. Constructor confluence makes the images of arrows exactly arrows of the normalized children. A local fold equation becomes equality of normal forms. Following a dependency sees a subtree, hence cannot increase constructor size. At an arrow-headed body the subtree is proper, forcing a strict decrease. This excludes every guarded return.

## Controls and reproduction

The Lean controls check a legal self-alias with a harmless graph cycle, a two-body alias/arrow return, a nonrecursive arrow fold with an original strict typing, and a true stream cycle with a typable original variable. Each of the latter two includes an actual marked positive source certificate.

From the repository root run `python3 -E -B research/work/Q087/fold-cycles/controls.py`. The checker takes every labeled table with zero through three vertices, atom and alias assignments, and all ordered pairs of arrow children drawn from the vertices and B. It compares directed reachability with independent alias unification and finite-tree construction, checking every solved equation by substitution. It returns 7,199 guarded cycles and 952 finite assignments among 8,151 tables. These counts concern the enumerated tables. They do not count positive terms. [Code](controls.py)

From `formal/` run `lake build Problem5.Work.Q087FoldCycles` and `lake env leanchecker Problem5.Work.Q087FoldCycles`. `uniformIff` states the exact constructor-level result. `everyCertificate` states the necessary term-level result.

## Remaining question

Can a term force every Fω assignment to obey a complete guarded cycle, or can Curry polymorphism always assign its occurrences different types? A guarded cycle alone is insufficient. Compare the known escaping stream examples and the positive stream-fold control before proposing a separator. [Stream question](../../../questions/Q014.md) · [All-input obstruction](../../../questions/Q022.md)
