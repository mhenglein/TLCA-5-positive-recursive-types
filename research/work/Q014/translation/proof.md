# A common selector type for streams with different remaining depths

Q014 · same-term translation chat · 4 December 2026 · base
`63a165756cb2e222d7251ff9629bfb9038d3614f`.

**Proved subcase.** Streams may be selected, wrapped in a data lambda, and
applied to data in any finite nesting. A shared selector can choose between
streams with different numbers of leading lambdas. One higher-kinded type
supports every consumer depth at which that selector is used. This gives
a closed family Mₘ in the exact one-cycle class for every m≥1, with both
conversions and a shared higher-order client. Full inclusion is **UNKNOWN**.
[Lean module](../../../../formal/Problem5/Work/Q014Translation.lean) · [Attempt and limits](attempt.md)

## Exact input and conclusion

Fix a well-kinded proper target data type Q in a kind context Δ. Write
Q⁰T=T and Qⁿ⁺¹T=Q→QⁿT. The source data domain D can be any simple type.
For data-only subterms a target Q is obtained by interpreting simple
atoms as proper types and arrows as arrows.

For a constructor b:*→*→* use the scheme

```text
Sel(b) = ∀F:*→*. ∀X:*. ∀Y:*. F X → F Y → F (b X Y).
```

The projections K=λx y.x and J=λx y.y have this scheme at the type-level
first and second projections. A neutral b in Δ retains both possibilities.
The source selector type is R→R→R with R=μp.D→p.

Stream expressions are seeds, a push λy.P, a peel P a, or a selection c P S.
These are their **literal subjects**, with y:D newly bound. At leaves fix
one target environment. Seeds have typings QᴴT for possibly distinct proper
tails T; data terms a have Q; each selector c has Sel(b) for some
well-kinded b. The same declarations remain in scope across all siblings.
Under a push, extend that context by y:Q. The analogous source leaf
declarations and typings (at R, D, R→R→R) suffice for a source derivation:
fold each push, unfold each stream before a peel, and use application twice
at a selection. For example, a closed fragment takes variables as seeds
and selectors and simple data terms over data binders. Abstract the
declarations and specialize or supply the selector projections as needed.

For desired output depth n compute the required seed depth recursively:

| Expression P | need(P,n) |
| --- | --- |
| seed | n |
| push of A | need(A,max(n−1,0)) |
| peel of A | need(A,n+1) |
| c A B | max(need(A,n),need(B,n)) |

**Theorem.** For all these inputs, if H≥need(P,n), there is a proper
residual type T and a typing of the literal P at QⁿT in the supplied
environment. H is always finite and can be computed before choosing the
seed declarations. The theorem does not assert necessity of this H for
an arbitrary Fω derivation. It permits multiple seeds and selectors.
The leaf premise also admits more general terms when their typings have
already been supplied.

## Proof

Induct on the expression. A seed with declared tail U can return the
residual Qᴴ⁻ⁿU. At a push, type the body under the new data binder. For
n>0 its demand is n−1. For n=0 use its whole arrow type as the residual.
At a peel the stream returns Qⁿ⁺¹T; apply it to the supplied argument.
At c A B use the two induction hypotheses at n to obtain QⁿX and QⁿY.
Instantiate the **same** c at F=λZ.QⁿZ, X and Y. Constructor β-conversion
gives Qⁿ(b X Y). This step exposes all n arrows even while b is abstract.
Using merely ∀X Y.X→Y→b X Y leaves b (QⁿX) (QⁿY) neutral and cannot
justify an ensuing peel in that environment. Lean checks the substitution,
both projection instances and the whole induction in `streamTranslation`.

## An unbounded exact one-cycle family

With variables c,x,a, define P₀=x and

```text
Pₘ₊₁ = (c (λy.Pₘ) Pₘ) a       (y fresh, two copies of Pₘ)
Fₘ   = λc x a.Pₘ
Mₘ   = λh.(λf.h (f K) (f J)) Fₘ
```

For every simple D, give c:R→R→R, x:R and a:D. Each push folds and
each peel unfolds. Fₘ has source type (R→R→R)→V, with V=R→D→R.
Taking h:V→V→o closes Mₘ. Here o is any result atom (atom 0 in Lean).
Both selector arguments have the same source type. The literal source
derivation is checked by `allSharedSource`. The embedding `sourcePositive`
maps R to the actual positive μ type and preserves the exact subject.

For m≥1 the *principal graph* has this one cycle. The same f takes K
and J, so their two projection schemas unify. Equating A→B→A with C→E→E
forces A=B=C=E=r. Thus every c has input, second input and result r.
At a deepest selection its second argument x has type r. Its first
argument λy.x also has type r, giving r=d→r. Applying a selection to
a forces a:d. All later selections therefore return r after their peel.
Every other y binder has type d by uniqueness of the domain of r.

For completeness, eliminate the remaining equations from the leaves
outward. In Pₘ the only intermediate not yet accounted for is c (λy.Pⱼ),
of type r→r. The two inner projection lambdas also have type r→r.
Fₘ introduces the finite arrow types D→r, V and (r→r→r)→V. The two calls
to f return V; the successive h calls have types V→o and o. The outer
abstractions introduce only arrows over these types. None of these equations
requires a second recursive expansion after stopping at r. In particular
a separate node of shape d→r only has an edge *into* r. The data vertex d
has no children. The push produces r and the peel uses it as a function.
This graph argument is an ordinary proof; the finite readbacks below check
the graph convention on concrete instances. The principal data vertex is
an atom. Source specialization to any simple D is a separate fact.

The demand for Pₘ is exactly n+m by the recurrence. In Δ extended by
b:*→*→*, assign c:Sel(b), x:QᵐX and a:Q. At n=0 obtain a residual U(b)
by the theorem. Abstract a,x,c, then generalize b. This types Fₘ at

```text
∀b. Sel(b) → QᵐX → Q → U(b).
```

Under the binder f this is one declaration. Instantiate it twice, using
the first and second type-level projections for the two calls, and give h
the corresponding two argument types. The result is a typing of the
literal Mₘ. Lean's `sharedClient` proves this last step for **any** closed
supplier of type ∀b.Sel(b)→T(b), with arbitrary proper T under b.
`allSharedBranches` applies it for every m, choosing Q and X closed.
The scheme may depend on m. Neither the two copies of Pₘ nor the two
calls of f require different declarations for their shared variables.

## Why a selector-independent residual fails

Take distinct rigid proper atoms Q,X, assume x:QᵈX, a:Q and d≥m≥1.
Suppose one fixed selector declaration Σ admits **both** closed K and J,
and the environment c:Σ,x:QᵈX,a:Q types Pₘ at a single W.
Substitute K for c and reduce. Each selection keeps the pushed branch,
then the application to a cancels that push. The result is x. Substituting
J gives x applied to m copies of a. Both would have type W.

In a typing of x, lookup starts at QᵈX. Generalization adds only vacuous
outer quantifiers, since Q and X occur in its fixed declaration.
Instantiation of these binders and constructor conversion leave the
normal arrow spine unchanged. Each of the m applications consumes one
arrow; the ultimate head remains rigid X. The two residual right spines
have lengths d and d−m, including under vacuous quantification. No single
W has both lengths. This is an ordinary all-finite-kinds obstruction to the
**specified fixed judgment**. The target derivation above evades its premise
by changing the result with b. At m=1 the residual for seed x:Q→X can be
written explicitly as b (Q→X) X. [Earlier spine invariant](../../Q012/round-three/spines.md) · [Curry Fω subject reduction, BLRU97 theorem 2.18](../../../../sources/originals/BLRU97.pdf)
