# A third-argument test for Urzyczyn’s U

4 December 2026. Codex Q005 Fω obstruction chat, issue #6. Base
`54aacf10a3d5de0482f64cc9a37c9eabe3c66a1c`. Bounded attempt completed.
Ordinary proof with Lean checks of the type assignments. Independent review pending.

## Exact question and source

Which domains can the literal triple self-application accept? Can one domain test
account for both uses of the outer binder? Application associates to the left.
All notation below abbreviates pure terms, including the argument of the outer redex.

```text
T = λf. λs. f s                   J = λq. λg. g q
D = λo. (o o) o                   I = λx. x
C[M] = (λr. h (r T) (r J)) M
U = (λr. h (r (λf. λs. f s)) (r (λq. λg. g q))) (λo. (o o) o)
```

**Published result.** KW-FSD §4.2, first paragraph (preprint p. 11), identifies
this U as Urzyczyn’s Fω-untypable term. Its sole free variable is h. Example 4
types U in the authors’ calculus with finite-set declarations. U97’s abstract
reports a strongly normalizing term untypable in Curry-style Fω. The U97 journal
page and the U93 conference page supplied abstracts. A title and author search
did not yield the primary exclusion proof in this pass. The calculations below
are independent of its intermediate lemmas. [KW-FSD](../../../sources/originals/KW-FSD.pdf)
· [U97](https://doi.org/10.1017/S0960129597002302)
· [U93](https://doi.org/10.1007/BFb0037122)

## Shared binder required by the outer application

Write Δ; Γ ⊢ M : A for Curry-style Fω assignment with a well-formed kind
context Δ and term context Γ. Types in Γ have kind *. Constructor binders may
have any finite kind. For **any** typing of C[M], the outer application requires
a kind and term environment Δ′; Γ′ and types R, B with these two judgments:

```text
Δ′; Γ′ ⊢ M : R             Δ′; Γ′, r:R ⊢ h (r T) (r J) : B.
```

**Inference from generation.** Strip the final subject-preserving rules to the
outer application. Its premises type the abstraction at R → B and the actual
argument at R in the same environment. Invert the abstraction at that arrow.
This is the redex case of BLRU97 Theorem 2.18, using its term abstraction
Lemma 2.17. The paper places weakening, conversion, kind generalization and
instantiation after the application, so Δ′; Γ′ need not equal the final
environment. Fω types have no term dependency, so the paper’s term product
specializes to an arrow. The two occurrences of r start from one assumption.
They may use different instantiations, operand types and result types.
Typing two separate copies of M would discard this requirement.
[BLRU97, §§2.3–2.4](https://doi.org/10.1016/S0168-0072%2896%2900036-X)

## A necessary condition for every usable arrow of D

Let V = λx. λy. (y x) x. For **every** well-formed Δ, Γ and types A, B of
kind * in Δ, the ordinary Fω judgment satisfies

```text
Δ; Γ ⊢ V : A    implies    Δ; Γ ⊬ D : A → B.                       (1)
```

**Proof.** If both positive judgments held, application would give D V : B.
But D V has an infinite sequence of ordinary beta contractions:

```text
D V → (V V) V → (λy. (y V) V) V → (V V) V → …
```

The last two steps repeat. This contradicts strong normalization for typable
pure terms, BLRU97 Theorem 2.21. Its Fω case concerns term assignment and
allows open contexts. The loop is independent of types, h, or a proposed
kind bound. The third occurrence matters: V V by itself reduces in one step
to the beta-normal form λy. (y V) V. More generally the same application
argument works for any M and W once an infinite reduction of M W is proved.
This is a test of a proposed arrow type. It never replaces the subject in
the target typability claim. [BLRU97, §2.4, Theorem 2.21](https://citeseerx.ist.psu.edu/document?doi=e78a8c9c4da877bc587df3930809ed63c86b1d99&repid=rep1&type=pdf#page=19)

## Proved special case and same-context control

Set P = ∀X:*. X → X, S = P → P → P and H = S → S → S. All three types
are closed. Brackets in this paragraph describe derivation steps. They add
no syntax to the subject. For f,s,q,g,x,y:P, the following judgments hold:

| Pure body | How to type it at P |
| --- | --- |
| f s | Instantiate f at P to obtain P → P and apply it to s. |
| g q | Instantiate g at P and apply it to q. |
| (y x) x | Type y x at P, instantiate that result at P, and apply it to x. |

Two abstractions give T:S, J:S and V:S. Thus, in every well-formed environment
and for every result B, (1) excludes D:S → B. Both outer operands do fit S.

Change just the actual argument of the outer redex, from D to D I. The literal
D, both uses of r, and free h survive. Under o:P, instantiate the first o at
P, giving o o:P. Instantiate that result at P and apply it to the last o.
Hence D:P → P. Since I:P, the *application* D I has type P and may instantiate
at S, giving D I:S → S. Under h:H, r:S → S, each of r T and r J has type S.
Apply h to both, abstract r, and apply the abstraction to D I. This proves

```text
∅; h:H ⊢ (λr. h (r T) (r J)) (D I) : S.
```

All positive steps use only System F. The exact lost premise is that D itself
must supply the outer argument type R. Here D I supplies R = S → S. In
particular the occurrence of D anywhere in a candidate cannot certify failure.
[Lean term definitions and derivations](../../../formal/Problem5/Work/Q005.lean)

## Ruled-out strategy: force V from any common operand type

There is a **closed** type S′ with T:S′ and J:S′ but no typing of V:S′ in any
well-formed environment. Define these closed types:

```text
⊥ = ∀X:*. X       L = ⊥ → ⊥       K = ∀Z:*. Z → L       S′ = K → K → L.
```

Under x:K, y:K, instantiate x or y at K, so each of x y and y x has type L.
Abstract twice to get the two operand typings. The following closed witnesses
refute V:S′:

```text
E = λa. a a                  W = λa. (a a) (a a)
F = λz. E                    G = λz. W
```

Assume a:⊥. One occurrence can instantiate at ⊥ → ⊥ and accept another at ⊥,
so a a:⊥. Instantiate one copy of that result at ⊥ → ⊥ to get
(a a) (a a):⊥. Hence E:L and W:L. Abstract an unused z:Z and generalize a
fresh Z to obtain F:K and G:K. No closed inhabitant of ⊥ is needed. If V:S′
then V F G:L, whereas the following sequence reaches a repeatable beta step:

```text
V F G →* (G F) F → W F → (F F) (F F) →* E E → E E → …
```

Strong normalization gives the contradiction, even in a larger well-formed
environment. Thus (1) settles the domain S and gives no exclusion at S′
using this V. Both types fit T and J, already at kind *. The negative results
use ordinary strong normalization. Lean checks the positive judgments, the
application implications, and the complete C[D I] control. It does not yet
supply strong normalization for the repository’s draft relation.
[Lean witnesses](../../../formal/Problem5/Work/Q005.lean)

## For Q002 and the next contributor

- **Use.** For any proposed translation of a fold into a ∀ scheme, test each
  claimed usable arrow of the unchanged term M. If W:A and M W loops, then
  M:A → B is impossible for every B in that same environment. Extra kind
  quantifiers cannot rescue an instantiation that yields that arrow.
- **What would invalidate the use.** Changing M or the argument may remove
  the loop, as D I illustrates. Changing the domain or its instantiation
  requires a new W:A derivation, as S′ illustrates. No positive-recursive
  derivation of D is assumed. Rejecting one proposed fold type leaves other
  translations and the TLCA question open.
- **Whole-candidate check from Q002.** Q002 reports a translation for any
  positive derivation with no fold inside an application premise. Finding
  one such derivation for a new whole candidate eliminates it. Finding a
  fold in one derivation leaves other derivations to consider. This sibling
  result is independent of (1). [Q002 checkpoint](https://github.com/mhenglein/positive-recursive-types/issues/3#issuecomment-7421582347)
- **UNKNOWN and next question.** Does S′ admit a closed W′:S′ with an
  infinite reduction of (W′ W′) W′? Such a witness would exclude D:S′ → B
  by the same argument. Neither such a witness nor a characterization of all
  interfaces R is established here. Urzyczyn’s full proof remains to be read.

## Checks for this pass

From `formal/`, run `lake env lean Problem5/Work/Q005.lean`. From the root,
run `python3.11 scripts/check.py` and `python3.11 scripts/check_formal.py`.
The issue handoff records the checked commit. New declarations stay in the
work module pending integration and its separate axiom inventory.
