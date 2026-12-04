# One fold can supply any finite number of folds at R

**Q012 ordinary reduction and Lean evidence.** Fix the free atom q and
R=μp.q→p. Allow any finite positive derivation with arbitrary valid types
and arbitrary unfolds, provided each fold concludes at this R. The theorem
also covers zero folds. For every such derivation of Γ ⊢ M:A, effectively
construct a pure term W with the following three properties.

1. Γ ⊢ W:A has exactly one fold whose conclusion is the immediate argument
   premise of an application.
2. W β-reduces to M.
3. In ordinary Fω, for every well-formed Δ, term context Π and type B,
   Δ;Π ⊢ W:B if and only if Δ;Π ⊢ M:B. Π and B are independent of Γ and A.

Take fresh c:(q→R)→R. Traverse the source derivation, following bound names
under abstractions. At a fold replace its premise's transformed subject N by
`c N`. For lookup, abstraction and application copy the term constructor.
An unfold keeps the transformed subject. The result M꜀ has a fold-free proof
at A under Γ,c. Both branches of every application refer to the same c. Put

```text
H = λx.(λy.y) x
W = (λc.M꜀) H
```

In H, assign x:q→R. Fold this occurrence of x to R and supply it to the identity
at R→R. Thus H has (q→R)→R with the sole fold in the required position.
The application to H restores Γ. This argument imposes no limit on binders,
unfolding depth or the number of later consumers. Lean uses de Bruijn indices
in `Marked` and checks the source construction in `shareFolds`. Its output is
a derivation in the exact `OneFold` judgment. The construction on named proof
trees above supplies the algorithm. The Lean theorem states existence in Prop.

Contract the outer beta redex, substituting the closed H without capture.
Every inserted call becomes H N and contracts twice to N. Inside lambdas
and both application branches, continue on the finite decoration tree. No
redex belonging to the original M needs to contract. This proves (2),
including nested marks at the same occurrence.

For the forward implication in (3), use ordinary Fω subject reduction on
these contractions. For the reverse, extend the target context by one
c:P, where P=∀X:*.X→X. In any given target derivation for M, at each marked
occurrence with type V instantiate that c at V and apply it to the occurrence.
If several marks coincide, repeat. Constructor generalization weakens all
assumptions together and preserves the closed P. Discharge c, then supply
the literal H at P using generalization and two ordinary identities.
Lean checks this direction in `wrapOmega` for arbitrary higher kinds and
contexts. The contraction proof and use of subject reduction are ordinary
metatheory for the published calculus. [BLRU97, theorem 2.18](../../../sources/originals/BLRU97.pdf)

**Consequences.** Universal inclusion for Q012 is equivalent to inclusion for
arbitrarily many folds at this same R, with arbitrary other unfolds. One
direction is subclass inclusion. In the other direction, apply Q012 to W,
then reduce to M. A separator for the larger class yields the same-term
separator W in the smaller class. W is a new candidate, not an Fω derivation
of M obtained by changing its subject. The direct translation of fold-only
proofs gives a typing of M without using this reduction.
[Same-term theorem](indexed-folds.md)

**Further boundary.** Even collapsing the number of unfolds at R to one can
hide repeated uses. In the same construction use a second fresh variable
u:R→(q→R), replacing every unfold at R by `u N`. Supply u with `λx.x`,
unfolding x exactly once inside this second helper. Retain all other unfold
rules. Both closed helpers have type P in Fω and erase by beta contraction.
This ordinary variant puts both operations behind shared functions. A proof
based on counting their syntactic rule occurrences must handle that reuse.

## Independent check of the fixed-image lemma

Reviewed the coordinator's note at
[e0bca3c](https://github.com/mhenglein/positive-recursive-types/blob/e0bca3ce0c1cd898bb2c39b81956a878f68a7a70/research/work/Q002/fixed-type-images.md).
**PASS** for constructor β-conversion and any finite kinds. With a declaration
g:D whose normal form has arrow at the root, lookup starts at D. Fresh kind
generalizations add only vacuous binders outside its normal form. Instantiation
of any kind removes such a binder. Substitution preserves the reduction of
its body to a normal form that omits the bound variable. Conversion preserves
this invariant. For D=Q→S the core strictly contains nf(S), so a finite normal
form cannot equal nf(S) after any number of vacuous prefixes. This also blocks
the one-fold application `f g` in the mandated context f:S→B, g:Q→S. By the
same variable argument every usable arrow of f still has domain S. The
literal application has easy typings in other contexts.

The finite telescope in that note gives sound sufficient System F certificates
when its atom images lie in System F. At depth zero its universal could
also instantiate at any later telescope. This extension still yields System F
and fails on the one-fold expanded 22K. The indexed construction instead puts
universals into arrow images, and its result type depends on the computed tag.
This explains why the fixed-image refutation and the new theorem coexist.
[Original boundary, TLCA5 p. 1](../../../sources/originals/TLCA5.pdf)
