# A System F typing for the first mixed eight-leaf tree and its iterates

Let S = λf g x.f x (g x) and K = λu v.u. Use the literal expanded combinators and left-associated applications. Define

    E₀ = K K                Eₙ₊₁ = (S S) Eₙ
    Mₙ = S (Eₙ K).

The assigned tree is M₂ = S (((S S) ((S S) (K K))) K). The master's printer displays it as `S(SS(SS(KK))K)`. It has eight leaves. For every n ≥ 2, Mₙ contains a positive codomain cycle in a single type class marked both as a lambda and as a function. Nevertheless **every Mₙ for n ≥ 1 has a closed System F typing**. Lean checks the entire target family and a positive typing for every n ≥ 0. [Lean derivations](../../../../formal/Problem5/Work/Q005Mixed.lean)

## Target judgment

Write R = ∀U:*.∀V:*.U→V→U. For all well-kinded proper types A,B, and any kind and term contexts supporting the premise,

    H : R→A→B  implies  (S S) H : R→A→A.

In the first S assign f the simple type (A→B→A)→(A→B)→A→A of the second S. Assign g:R→A→B and x:R. In f x, specialize x at A and B to get A→B→A. In g x, use x at R. This gives f x (g x):A→A and types the literal two applications. The general rule `doubleSAt` also accepts any proper R for which an occurrence at R can be used at A→B→C; the new result is then R→A→C. This works at arbitrary ambient kinds. The concrete constructions need only System F.

K K has type R→A→(A→A), since the second K has type A→A→A. Applying the rule once gives E₁:R→A→A. It then gives Eₙ:R→A→A for every n ≥ 1. Supply the actual closed K:R and take A=V→W. The final S takes Eₙ K:A→V→W. Its simple type now proves the literal judgment

    Δ; Γ ⊢ Mₙ : (A→V)→A→W       (n ≥ 1, A=V→W).

Here V,W are arbitrary proper types in Δ. For a closed judgment take empty contexts and V=W=∀X:*.X→X. The repeated combinator receives a closed inhabited scheme R. This proof also works with any seed H:R→A→B in place of K K at that chosen A. The coordinator independently reports a literal certificate for M₂ using a bottom-typed binder. [Issue checkpoint](https://github.com/mhenglein/positive-recursive-types/issues/6#issuecomment-7425806180)

## Source judgment

Take a free type atom q and T = μt.q→t. The only occurrence of t is positive. Set X=T→T→T. In the second K of K K, type u:T and λv.u:q→T. Fold the latter at T *before* abstracting u. Thus K:T→T and E₀:X→T→T. The ordinary simple typing of the two S leaves in each iteration propagates Eₙ:X→T→T. Supply K:X, giving Eₙ K:T→T. In the last S put f:T→T, g:T→q, x:T. Unfold f x:T to q→T and apply to g x:q. This yields

    ∅ ⊢ Mₙ : (T→q)→T→T          (n ≥ 0).

Only the seed's inner lambda needs a fold and only the final S's function subterm needs an unfold in this derivation. These conversions occur inside application premises. [iteratePositive and frontierPositive](../../../../formal/Problem5/Work/Q005Mixed.lean)

## Why the graph filters miss every n ≥ 2

Use the ordinary simple-type equations of the literal finite tree. Each application equates its function type to an arrow from argument to result. Each lambda contributes its parameter and body as its arrow children. Merge equal nodes and merge the corresponding children of equal arrows. The following are identities in that quotient graph. They also follow by expanding each S or K and applying just these two operations.

1. An occurrence of (S S) applied to H has equations H:X→A→B, X=A→B→C, result X→A→C. This follows by typing the first S's body f x (g x), identifying f with the second S, then matching its two argument slots. Consequently all n stages share their first two inputs X,A, and Eᵢ:X→A→Bᵢ with X=A→Bᵢ₋₁→Bᵢ for 1 ≤ i ≤ n.
2. For n ≥ 2, comparing successive expressions for X gives B₀=B₁=…=Bₙ. The K supplied to Eₙ has type X, forcing Bₙ=A. Hence E₀:X→A→A. Since E₀=K K, its second K must have type A→A. The inner lambda λv.u of that K has type A, and its body u has the same type A. Therefore the quotient has a codomain self-loop **A=q→A**, and A is marked as the type of a whole lambda.
3. The outer S receives f=Eₙ K:A→A. Its subterm f x has type A and occurs as the function of (f x)(g x). Consequently the *same* class A is marked as a function. The singleton {A} carries a cycle inside both mark sets and their intersection. A single feedback cut disjoint from either mark set cannot handle this graph. The checked source derivation above gives positive typability independently of any search verdict.

For a direct replay from a checkout containing the coordinator's `signed_graph.py` and `sk_frontier.py`, use the following in their parent directory. The graph proof above is independent of node numbering.

```python
from sk_frontier import display, expand
from signed_graph import certificate, omega_filter, term_graph

h = ("K", "K")
for n in range(7):
    term = ("S", (h, "K"))
    nodes, root, lambdas, calls = term_graph(expand(term))
    status = omega_filter(nodes, lambdas, calls)
    print(n, display(term), status)
    if n == 2:
        assert display(term) == "S(SS(SS(KK))K)"
        assert len(certificate(nodes)) == len(nodes) == 23
        assert nodes[12] == (22, 12) and 12 in lambdas & calls
    h = (("S", "S"), h)
```

The literal replay returned `simple` for n=0,1 and `unresolved` for n=2,…,6. That finite run checks parentheses, tags and the concrete example. Steps 1–3 give the unbounded graph result. It concerns the specific quotient-graph filters. It makes no assertion that every possible positive typing of Mₙ must use both rules.

## Handoff for the mixed frontier

A recursive class used both at a lambda and as a function can persist for arbitrarily many iterations while a single inhabited polymorphic K scheme types the whole subject. To reuse the target rule, find one type R simultaneously usable at A→B→C and accepted as the actual argument of H. A new subject that blocks this particular choice still needs an exclusion covering every admissible Fω typing. Whether a different mixed constraint can force that exclusion remains open.

## A mixed family with an all-kinds restriction on both declarations

A separate search in closed pure lambda syntax produced the 12-node β-normal term

    N₁ = λx y.(y x) (x (y (λz.x))).

For k ≥ 1 let Wₖ(x) = λz₁…zₖ.x, with fresh binders, and let Nₖ use Wₖ(x) in the same position. The target restriction below only needs the two calls y x and y Wₖ(x) on the same declarations. Other subterms, further weakenings and the final result type are arbitrary.

**All-kinds ordinary theorem.** Suppose a well-formed Curry Fω context declares y at a type with β-normal form ∀ū.D→E, where no uᵢ occurs in D. Suppose x's declared type has β-normal form ∀v̄.F→B, where no vᵢ occurs in B. Then there is no derivation containing typings of both calls in compatible weakenings of this context. The bound constructors may have arbitrary finite kinds. D can contain arrows and quantifiers, F may depend on v̄, and E may depend on ū.

1. The fixed-domain invariant for y forces both argument occurrences to have normal type D, up to fresh weakening. Its dual for x says that **every** retyping of bare x has normal form ∀w̄.F′→B, up to fresh weakening. To check the dual, lookup starts with this shape. Fresh generalization adds a prefix. Instantiation substitutes in F′ and can change its head, but preserves the normalized B and the displayed arrow. Conversion preserves the entire normal form. The invariant can equivalently be maintained through each rule with all current prefix variables absent from B. This gives a strict occurrence of B in every assignable normal type of x. [Fixed-domain proof](../../Q002/fixed-domains.md) · [BLRU97, lemmas 2.8 and 2.17](../../../../sources/originals/BLRU97.pdf)
2. From y x, D has this ∀w̄.F′→B shape. At y Wₖ(x), instantiate that prefix with fresh rigid variables at the same kinds. Weakening the second typing and opening its prefix gives Wₖ(x):F″→B. Invert its first abstraction. Its body Wₖ₋₁(x) (with W₀(x)=x) must have type B. If k=1, the bare x must inhabit B itself, contradicting step 1.
3. For k>1, strip the remaining abstractions one at a time. A type of an abstraction in constructor normal form starts with a universal prefix followed by an arrow. Rigidly open the prefix and invert the arrow. Opening with fresh variables only renames bound occurrences and drops the opened quantifiers; taking the codomain then strictly decreases the finite constructor count. Thus the terminal x has a normal type of size at most |B|, whereas every typing of x from step 1 has size strictly greater than |B|. Fresh kinds and term binders preserve these counts. This proves the stated incompatibility across all legal instantiations.

**Positive control.** For a free type atom v set T=μt.(t→v)→t and Q=T→v. The two domain crossings and the final codomain occurrence make t positive. Give x:T and y:T→Q. The tower Wₖ(x) has type T by k successive abstractions at Q and folds to T, starting with x:T. Unfold the function occurrence of x and obtain x (y Wₖ(x)):T. Apply y x:Q to that term. This proves ∅ ⊢ Nₖ:T→(T→Q)→v. At k=1 the quotient has x=X, y:X→Y, Y=X→v and X=Y→X. Indeed y sees x and λz.x at the same input, while x consumes the result of y. Thus X carries a codomain self-loop and is marked as both a lambda and a function. Lean checks the source judgment at k=1. [wrappedPositive](../../../../formal/Problem5/Work/Q005Mixed.lean)

**Sharp target controls.** Write P=∀U:*.U→U. For N₁ each restriction can hold separately in an actual closed System F typing.

| Type of x | Type of y | Result of the body | Uses |
| --- | --- | --- | --- |
| P→P | ∀U:*.U→P | P | The argument x has type P→P and λz.x has type P→(P→P). Instantiate y separately at both. |
| P | (P→P)→P | P | Instantiate x at P to give it type P→P as a y argument. Under z:P the body x:P gives the lambda that same type. |

In both rows y x:P can then be instantiated at P to finish the outer application. The first row extends to Nₖ by specializing y at the k-arrow type of Wₖ(x). Both exact N₁ judgments are checked. [wrappedFixedCodomain and wrappedFixedDomain](../../../../formal/Problem5/Work/Q005Mixed.lean)

This rules out a *combination* of target declarations for a positively typable mixed subject. It does not rule out the subject. A further separator attempt using these calls would need independent constraints forcing **both** the fixed input of y and fixed output of x in every typing.
