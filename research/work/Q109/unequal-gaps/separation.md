# A closed term for TLCA Problem 5

The answer is **yes**. The closed term M below has a positive recursive type and has no Curry-style Fω type at any finite kind order. Lean proves the original existential proposition in [Solution.lean](../../../../formal/Problem5/Solution.lean).

Use application left-associatively. Each letter on the right is a textual abbreviation for the indicated pure lambda term.

```text
K   = λr z. r
Lₐ  = λr. r a
F   = λg y. g (λz. g (g y))
M   = λa x. (λf. (f Lₐ) ((f K) x)) F
```

After expanding K, Lₐ and F, M has 28 nodes when every variable, application and lambda counts once. It is closed. In particular a in Lₐ is bound by the first lambda of M. Both occurrences of f refer to the *same* bound variable. The result concerns the displayed raw term. The [named syntax and its checked reading](../../../../formal/Problem5/Work/Q109Witness.lean) can be compared directly with the [original question](https://tlca.di.unito.it/opltlca/opltlcasu12.html).

## Positive typing

Fix a type variable o and set R=μX.o→X, G=R→R. The only occurrence of X in o→X is positive. The two rules in Problem 5 let the *same* term move between R and o→R.

- With r:R and z:o, the term r has type R. Thus λz.r has type o→R and folds to R. This gives K:G.
- With a:o and r:R, unfold r to o→R and apply it to a. This gives Lₐ:G.
- With g:G and y:R, the expression g(g y) has type R. The lambda λz.g(g y) has type o→R and folds to R. The final application of g has type R, so F:G→G.
- Take x:R and f:G→G. Then (f K)x:R and f Lₐ:G. The body of M therefore has type R. Closing both outer binders gives M:o→R→R.

The proof uses an empty term context. Lean checks it once with binder indices (`Q109Witness.source`) and once with named recursive types (`namedSource`). The only named substitution replaces X in o→X, whose body contains no binder. [Lean proof](../../../../formal/Problem5/Work/Q109Witness.lean)

## How one shared declaration is forced

Assume an arbitrary Curry-style Fω typing of M. The two uses of f may instantiate their type variables differently. Look at the single derivation that assigns a type to the actual argument F of the outer application. Strip conversion, constructor generalization and instantiation until the introduction for λg is exposed. Its premise types the body of F under a declaration g:G₀ in a finite kind context Δ. Keep this *one* premise fixed.

Every use of f at an arrow domain starts from that same declaration for F. Under term-level universal rules its leading quantifiers may change. At the final arrow, its input is always convertible to G₀σ for a well-kinded substitution σ out of Δ. This follows by induction over the universal prefix. Substitutions compose through an arrow and lift under a universal binder. Constructor conversion preserves the components of an arrow. An unconsumed leading universal cannot convert to an arrow. As a result, K has type G₀σₖ and Lₐ has type G₀σₗ, possibly in different well-formed environments. No common choice of σ is required.

The kernel proof first leaves one extra redex K(g(g y)) inside F. Contracting it produces λz.g(g y). The parameter of that K-redex occurs once. The checked linear-expansion theorem therefore gives equivalence of typability across this one contraction in its actual context. It never expands the redex that duplicates f. [Actual calls](../../../../formal/Problem5/Work/Q109CallbackOrigin.lean) · [Shared domain](../../../../formal/Problem5/Work/Q109SharedDomain.lean) · [Exact contraction](../../../../formal/Problem5/Work/Q109Witness.lean)

## Why higher kinds cannot supply both operations

Normalize constructors by type-level β-reduction. In a proper type, remove outer universal binders and follow the result of every arrow, skipping any further universals on that path. The number of arrows visited is its **right-spine length**. The remaining expression is a variable possibly applied to other constructors. That variable is the terminal head. It may have any finite kind.

A constructor substitution preserves every arrow already on this path. If it also preserves the terminal variable as a variable-headed constructor, it preserves the length exactly. Quantifiers require tracking which surrounding binders still protect that variable. Both facts follow by induction over the type and are invariant under conversion. [Spines and substitution](../../../../formal/Problem5/Work/Q103JointFamily.lean) · [Lower bounds](../../../../formal/Problem5/Work/Q109EndpointBounds.lean)

If G₀ has zero right-spine length, its head comes either from Δ or from a leading universal of G₀. In the first case the generic g cannot consume even one argument, including under the local type rules in its body. But the body calls g. In the second case every ambient substitution leaves that head bound and the length zero. K has two leading lambdas, which is impossible at such a type. Thus G₀ normalizes to ∀k₁…kᵣ.A→B, with any finite number of leading quantifiers, including zero. Open these quantifiers at fresh variables in both operation typings. Write s and t for the right-spine lengths of A and B before ambient substitution. [Opening leading universals](../../../../formal/Problem5/Work/Q109TelescopeViews.lean)

Each gap in F occurs where a call to g consumes another call’s result below n extra lambdas. The subterm g(g y) gives n=0. The outer application g(λz.g(g y)) gives n=1. On an exact generic input, such a gap forces t+n≤s. On an exact generic output it forces s≤t+n. For an input ending at a prefix variable, fresh opening preserves its exact length at Lₐ. Applying r once removes one arrow, so peel requires t+1≤s. For an output ending at a prefix variable or at a variable quantified inside B, fresh opening preserves that output at K. The returned lambda introduces at least one arrow above its input, so push requires s+1≤t. [Gap bounds, push and peel](../../../../formal/Problem5/Work/Q109EndpointBounds.lean)

Here “ambient” means declared in Δ. A “prefix” variable is bound by one of the r outer quantifiers. A variable bound inside A or B belongs to neither group. Every possible pair of terminal heads occurs in one row.

| Head of A | Head of B | Incompatible requirements |
|---|---|---|
| Prefix | Ambient | The zero gap needs s≤t. Peel needs t+1≤s. |
| Prefix | Prefix or inside B | Push needs s+1≤t. Peel needs t+1≤s. |
| Ambient or inside A | Ambient | Both generic endpoints are exact. The two gaps require s=t and s=t+1. |
| Ambient or inside A | Prefix or inside B | The zero gap needs t≤s. Push needs s+1≤t. |

Each row is impossible. This excludes all kind contexts, constructor substitutions, term environments and result types. It includes polymorphic endpoint types, higher-kinded neutral applications and β-convertible constructor presentations. [Four-case theorem](../../../../formal/Problem5/Work/Q109TelescopeObstruction.lean)

The direct named Curry presentation uses the same pure application and lambda terms. Named assignments translate to Omega, including capture-free substitution and α-conversion in both constructor binders. This is the direction needed to apply the contradiction to published Fω. [Named rule comparison](../../Q006/normal-assignment/result.md) · [Named assignment theorem](../../../../formal/Problem5/Work/Q006NormalAssignment.lean)

## The source has one recursive vertex

The exact source graph has eight vertices. Its only cyclic vertex is 4, with edges (3,4). Vertex 3 is a leaf. Vertex 4 is both a lambda result and a function at a literal application. The independent graph script checks its input against the Lean witness by reflexivity, then runs the repository’s finite equation solver and enumerates every cyclic vertex. This settles the one-cycle condition in Q014. Run `python3 research/work/Q109/unequal-gaps/check_graph.py` from the repository root. [Graph check](check_graph.py) · [One-cycle question](../../../questions/Q014.md)

## Reproduce the formal result

From a clean checkout, run the following commands. The first checks the solution and prints the axiom dependencies of the existential theorem. The last command replays the complete repository proof audit and registered experiments in a fresh clone.

```sh
(cd formal && lake build Problem5.Solution && lake env leanchecker Problem5.Solution && echo "import Problem5.Solution
#print axioms Problem5.Solution.separation" | lake env lean --stdin)
python3 research/work/Q109/unequal-gaps/check_graph.py
python3 scripts/reproduce.py --formal --output /tmp/problem5-reproduction
```
