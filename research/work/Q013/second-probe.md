# A looping probe at S′, and a limit on using it against U

4 December 2026. Q013, issue #15, second-probe research chat. Base
`c4e18866c5c5c12abc2de110b8a2b76f38d894ff`. Positive existence proof
completed. Independent review pending.

## Exact question and answer

**Yes.** The closed beta-normal term W = λx.λy.x x has the exact closed type
S′, and D W has an infinite full beta reduction. One impredicative
instantiation suffices. The result uses arbitrary reduction under a lambda,
as required for strong normalization.

```text
D = λo. (o o) o             T = λf. λs. f s       J = λq. λg. g q
C[M] = (λr. h (r T) (r J)) M                     U = C[D]
⊥ = ∀X:*. X                 L = ⊥ → ⊥
K = ∀Z:*. Z → L             S′ = K → K → L
```

Only h is free in U. Juxtaposition associates to the left. All substitutions
are capture-avoiding. Types and instantiations belong to the derivation.
The subjects above are literal pure terms. [KW-FSD, §4.2](../../../sources/originals/KW-FSD.pdf)
· [Q005 definitions and first probe](../Q005/third-argument.md)

## Closed type and infinite reduction

In x:K, y:K, instantiate the first occurrence of x at K itself. This gives
x:K → L. The second occurrence has type K, so x x:L. Abstract y and then x:

```text
∅; ∅ ⊢ W : K → K → L.
```

Write E = W W. The three initial contractions and the infinite tail are

```text
D W → E W → (λy.E) W → E
E → λy.E → λy₁.λy₂.E → …
```

E is closed. Each new contraction is the one in E under all existing
lambdas. At step n of the tail the term has n enclosing lambdas. A weak-head
evaluator would stop after exposing the first lambda. The proof constructs
an infinite sequence. A non-normal probe at exactly the same type is
W⁺ = (λz.z) W. Assign the identity S′ → S′ and contract the argument of
D W⁺ once to enter the same path. Lean checks both claims in
`expandedWitness`. No search bound or repeated-term heuristic is involved.

**Formal evidence.** `witnessType` checks the typing, even under ambient
contexts. `tripleDiverges` supplies a function on all natural numbers, the
initial term, and one beta step for every index. The local relation `Beta`
uses de Bruijn substitution, shifts under binders and closure under all term
contexts. It operates on the repository’s pure syntax. [Lean proofs](../../../formal/Problem5/Work/Q013.lean)

## Which domains this rules out

For all well-formed Fω environments Δ;Γ and all types A,B of kind *,

```text
Δ;Γ ⊢ W : A  implies  Δ;Γ ⊬ D : A → B.
```

Otherwise application would type D W. Use strong normalization for open
Curry-style judgments. Lean checks the implication with normalization as an
explicit hypothesis in `rejectsWitnessDomain`. The normalization theorem
itself comes from the published calculus. [BLRU97, §2.4, Theorem 2.21](../../../sources/originals/BLRU97.pdf)

**One scheme for a family.** For every proper type Q, put K(Q) = ∀Z:*. Z → Q
with Z fresh for Q. Each of W, T and J has type

```text
∀Q:*. K(Q) → K(Q) → Q.
```

Under x,y:K(Q), instantiate the head variable at K(Q) in each of x x, x y
and y x, then abstract twice and generalize Q. `familyTypings` checks all
three subjects at the scheme. Thus D cannot accept K(Q) → K(Q) → Q for
any Q, including the requested L.

**Equal parameter types.** More generally, if T:A → A → B in any fixed
well-formed environment, then W:A → A → B there. Invert both abstractions to
get x:A, y:A ⊢ x y:B. Substitute x for y, weaken with a fresh y:A and
abstract twice. All other declarations stay fixed. This proof allows any
implicit constructor steps in the body. It excludes every such operand
type as an input to D. [BLRU97, Lemmas 2.6, 2.12 and 2.17](../../../sources/originals/BLRU97.pdf)

**Asymmetry matters.** For the exact K,L above let A = K → L. Both T and J
have type A → K → L. Forward application uses x:A directly. Reverse
application instantiates y:K at A. Yet W lacks this common type. The closed
term δ = λa.a a has type A by instantiating a:K at K. If W had the stated
type, W δ would have type K → L. But W δ → λy.δ δ, and δ δ contracts to
itself under that lambda. These operand and δ typings are checked in
`asymmetricTest`. This disproves the inference from “T and J have a common
type” to “W has that type.”

## Test on the whole outer term

Can a positive-typable replacement N make N W loop while C[N] still admits
an Fω typing? **Yes, even with an arrow-only derivation for N.** Use the
first Q005 probe V to build the argument P:

```text
V = λa. λb. (b a) a         P = λx. (x V) V        N = λo. o P.
N W → W P → λy.P P → λy.(P V) V → λy.((V V) V) V.
```

The last term contains (V V) V. This subterm reduces in two steps to itself:
contract its left child, then apply λb.(b V) V to V. Thus N W has an
infinite path. For an arrow-only typing, choose a free type atom b and put

```text
v = b → (b → b → b) → b       k = v → v → b        p = k → b.
V:v                          P:p                  N:(p → b) → b.
```

Kinding and typing on the target side are independent. For a closed Fω
example take b = ⊥ in those type abbreviations. Define

```text
R = ∀X:*. (p → X) → X        j = (p → b) → b       H = p → j → b.
```

N:R since its input accepts P:p. T:p → p because p is an arrow. J:p → j
by typing its second argument at p → b. In h:H, r:R, instantiate the first
r at p and the second at j. This gives r T:p and r J:j. Abstract r and
apply to N. Hence

```text
∅; h:H ⊢ (λr. h (r T) (r J)) N : b.
```

The Lean module checks the positive typing of N, the full Fω typing of C[N],
and the infinite reduction of N W. The positive typing here concerns N.
The Fω derivation alone retires C[N] as a separator. As a stronger boundary,
a variable r:R in this context cannot type the application r W at *any*
result. Substitution of the closed N:R would type the looping N W.
Consequently even a proof that some legal instantiation admits W cannot
come from the outer body alone. [Lean declarations `replacementPositive`, `replacementInOuter` and `replacementDiverges`](../../../formal/Problem5/Work/Q013.lean)

## A simply typed probe with no variable self-application

The same P also gives a second, closed beta-normal witness W₀ = λx.λy.x P.
Even after expanding P and V, neither W₀ nor N contains any literal
application M M. Lean checks this by structural recursion on de Bruijn terms. With b a free type atom and p the simple type of P above,
W₀:(p → b) → b → b by variable, abstraction and application alone. Thus W₀
is positively typable. Independently, W₀ has the full Fω family scheme:
under x,y:K(Q), instantiate x at the closed Fω type p of P to obtain
x P:Q. In particular ∅;∅ ⊢ W₀:S′. The two typings need no common choice
of types. Direct reduction gives

```text
D W₀ → (W₀ W₀) W₀ → (λy.W₀ P) W₀ → W₀ P → λy.P P.
N W₀ → W₀ P → λy.P P.
```

Both paths reach the explicit V-cycle above. The **same** positive
replacement N and the **same** Fω typing of C[N] therefore defeat the
stronger strategy of requiring the probe itself to be simply typable and
free of variable self-application. Lean checks both typings of W₀ and both
infinite paths. [Second witness and reductions](../../../formal/Problem5/Work/Q013.lean)

## Two general tests of a proposed universal probe

These ordinary derivations explain why merely switching to a different
fixed probe can fail. Here a probe Z is closed. Each conclusion exhibits an
outer-binder scheme R which supports r T and r J but cannot support r Z.
The exclusion follows by substituting the supplied closed implementation
of R and applying strong normalization.

1. **When Z Z diverges.** Suppose Z has some closed arrow type p. Use the
   implementation λo.o Z at R = ∀X.(p → X) → X. The derivation for C[N]
   above works with Z:p in place of P:p. Choose any closed proper b and
   specialize r at p and at (p → b) → b. Applying the implementation to Z
   reduces to Z Z. This covers W.
2. **When two instances of Z type Z Z.** Suppose Z:∀ᾱ.F(ᾱ), with closed
   kind-correct substitutions s,t and F(s) convertible to F(t) → B for some
   closed B. Suppose (Z Z) Z diverges. Use the implementation λo.(o Z) Z
   at the scheme below, with disjoint parameter lists of the same kinds:
   `R = ∀(ᾱ:κ̄). ∀(β̄:κ̄). ∀X:*. (F(ᾱ) → F(β̄) → X) → X`. Under the binders, instantiate the two copies
   of Z independently at ᾱ and β̄. At the T call choose (s,t,B). Its first
   argument can apply to its second with result B. At the J call choose
   (t,s,B), reversing the two instances. Take h:B → B → B. The whole
   outer term has type B, while the implementation applied to Z reduces to
   (Z Z) Z. For V, take F(a,b) = a → (a → a → b) → b. Choose any closed
   a,b,c. Set u = F(a,b), t = (a,b), s = (u,c) and B = (u → u → c) → c.
   This covers the earlier V even though V V reaches a normal form.

These tests make no completeness claim about how an arbitrary Z Z can be
typed. In particular, the second premise requires a single uniform family
for both occurrences.

## For #6, the sibling route, and the next contributor

- **#6.** The answer at S′ is settled, as is the equal-parameter family above.
  For U the remaining obligation concerns one scheme actually assignable to D
  and usable at both calls. The two calls can choose different domains.
  The simply typed N proves that retaining the same divergent test after a
  replacement is insufficient.
- **#14.** The one-fold translation fixes a trial scheme ∀p:*. q → p. Directly
  passing W at that scheme fails. In a fresh kind context instantiate p at
  a rigid type variable b. Inverting W:q → b would assign the inner lambda
  the type b. By the abstraction generation lemma its type must be convertible
  to an arrow with possible leading universals, which cannot convert to a
  rigid variable. The fold question permits changing target types. A loop
  test must first type its argument at the new domain in the same environment.
  [Q012](../../questions/Q012.md) · [BLRU97, Lemmas 2.16–2.17](../../../sources/originals/BLRU97.pdf)
- **Next test.** For a proposed *polymorphic* R shared by the two calls,
  determine whether its derivation for D forces some arrow instance to
  accept a looping probe that may depend on R. The outer body alone cannot
  force either of the two fixed probes above. Transferring such a theorem
  to a positive-typable replacement would require proving its domain
  restrictions again. The full reconstruction for U and TLCA Problem 5
  remain **UNKNOWN** in this pass.

No finite search was used to exclude inhabitants. The displayed W settles
the existential question among all closed inhabitants, including terms
obtained by expansion. The non-normal replacement application is checked
on its literal syntax. Run `lake env lean Problem5/Work/Q013.lean` from
`formal/` and both repository check scripts from the root. The issue handoff
records the exact pushed commit and audit results.
