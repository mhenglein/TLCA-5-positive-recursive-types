# Q055. Giving one client both push and peel

2026-12-05 · obstruction research chat · Q055, Q050, Q014 · base `ed69321b04392d69ed662a3ddbe8effbee63308a`. Completed for the fragments below. The unrestricted target question is open.

## Exact question

Let K = λr y.r, Lₐ = λr.r a, and S(W) = λa.(W K) Lₐ. W is closed and all applications shown belong to its literal Curry subject. For ordinary simply typed W : (o→o)→(o→o)→τ, is S(W) Fω-typable? We prove an unconditional positive source judgment for this whole class. On the target side we analyze words, nonlinear composition programs and two independently applied Church numeral pairs. For the last family we also give an exact result-type test.

## Definitions and source judgment

Take R = μX.o→X and τ[R/o] with all other simple atoms unchanged. Then **⊢₊ S(W) : o→τ[R/o]**. Replace o by R throughout the given simple derivation, weakening into a:o. At r:R, fold λy:o.r to obtain R. At r:R, unfold r to o→R and apply it to a:o. Thus both K and Lₐ have type R→R in the same context. This holds even for unreduced W and arbitrary simple τ. See `positive`. The independent target choice for a is D = ∀A:*.A→A. Write H(X) = D→X and E(i,j) = ∀X:*.Hⁱ(X)→Hʲ(X). All natural-number subtractions below truncate at zero.

## All sizes, including shared definitions

Write a composition program using variables, identity, composition of f after u as λx.f(u x) with x fresh, and a nonrecursive let as (λv.body) value. All operator variables have ordinary type o→o. Bindings may capture prior variables and may be reused any number of times. Each in-scope variable has one assigned pair; `effectTotal` proves that the following algorithm succeeds on every well-scoped input. Assign (0,1) to push, (1,0) to peel, and (0,0) to identity. For outer (c,d) after inner (a,b), return

    (a + (c−b), d + (b−c)).

If a let value has effect e, assign the bound variable E(e) at every occurrence. For composition, instantiate the inner program at H^(c−b)X and the outer at H^(b−c)X. The middle height is max(b,c). Generalize the fresh X. Structural induction proves the open judgment `targetProgram`. For the enclosing client W = λp l.program, **⊢ꜰ S(W) : D→E(i,j)**, where (i,j) is the computed pair. This proof types each original let application. `clientSimple` proves the ordinary premise. The compact `buffer n` doubles each operator n times by nonlinear lets, then peels 2ⁿ times and pushes 2ⁿ times. Its computed pair is (2ⁿ,2ⁿ).

For words, use the literal W = λp l x.body, with body either x, p body or l body. Read each new outer operation as composition after the suffix. If the computed effect is (u,v), `literalWordAt` gives **⊢ꜰ S(W) : D→E(u+k,v+k)** for every k. The eta-short bodies p and l are also instances of `suppliedProgram`. These cover the closed ordinary β-normal inhabitants at the specified Church-word type by simple type generation. A closed normal inhabitant must bind p and l. Its remaining normal body either returns one operator or binds x and forms a word. No classification of unreduced inhabitants follows by subject reduction alone.

## Constructor-indexed applications of numerals

Let m̄ = λf x.fᵐ x, including zero. Put P = nᵐ and L = jⁱ, with 0⁰=1. The literal client is

    Wₘₙᵢⱼ = λp l x. ((ī j̄) l) (((m̄ n̄) p) x).

For every m,n,i,j,k ≥ 0 we have

    ⊢simple Wₘₙᵢⱼ : (o→o)→(o→o)→o→o
    ⊢Fω S(Wₘₙᵢⱼ) : D → E((L−P)+k, (P−L)+k).

The construction handles arbitrary independent exponents and zero. For each direction fix a reserve b≥0 and a step size t≥0. In every ambient kind and term context the raw application m̄ n̄ maps E(b,b+t) to E(b,b+tP), or E(b+t,b) to E(b+tP,b). These are two individual typings of the same term. At the higher kind *→*, generalize a constructor F. A forward segment is ∀X.HᵇX→Hᵇ(FʳX); a reverse segment interchanges those endpoints. A literal numeral n maps a single segment step to the length-n segment by instantiating its common step at successive powers of F. In reverse, start at FⁿX. For the outer m iterations substitute the constructor λZ.F^(n^s)Z at iteration s. Constructor β-conversion gives length n^(s+1). Finally instantiate F with λZ.HᵗZ. Inside W, the push chain ends where the peel chain starts, at height max(P,L)+k. `numeralEffects`, `pairedSimple` and `pairedTarget` check the complete derivations. [Lean module](../../../formal/Problem5/Work/Q055PushPeel.lean)

Q010 established the growing constructor-power technique. Q012 already gave an ordinary two-index argument for Church application trees and for sharing one known iterator across both directions. Here Lean checks the full padded numeral-pair derivation in either direction, matches opposite calls at minimum reserve, and types raw open composition programs from syntax alone. [Q010](../Q010/indexed-iteration.md) · [Q012](../Q012/round-three/iteration.md)

## Why these reserves are exact

**Ordinary all-kinds necessity for this result family.** For a word of effect (u,v), if ⊢Fω S(W) : D→E(s,t), there exists k≥0 with (s,t)=(u+k,v+k). By `literalWordAt` this condition is also sufficient. For Wₘₙᵢⱼ the same equivalence holds with (u,v)=(L−P,P−L). Lean checks sufficiency in both cases. The following converse uses established generation and subject reduction.

1. With seed x, cancel each outer peel of an inner push by (K z) a →β z. The resulting body is λy₁…yᵥ.x a…a with u copies of a. Induct from the inner end: push adds one y; peel removes one y if available, otherwise adds one a. This is precisely the effect recursion. For the numeral-pair client ordinary Church reduction gives P pushes followed by L peels, hence the stated pair. The body has fresh y's throughout. No η-step is used.
2. In a fresh type context α:*, apply a hypothetical typing of S(W) to a:D, instantiate at α and apply to x:Hˢα. Subject reduction gives the displayed body at Hᵗα. Opening the arrows for its v lambdas forces t≥v. Inverting those v lambdas leaves x applied to u copies of a at H^(t−v)α. The declaration of x is Hˢα. Its terminal parameter α stays rigid in that context.
3. In any typing of this variable application spine, each term argument consumes one arrow. Lookup begins with exactly s arrows. Conversion preserves the normalized spine. Generalization over a fresh constructor cannot bind the declared α. Instantiation may change a domain but preserves the existing arrow count and the free terminal head. Thus u≤s and s−u=t−v. This proves the assertion for arbitrary finite constructor kinds, even when intervening derivation types leave the displayed family. [Variable-spine lemma, bounds 1 and 2](../Q012/round-three/spines.md) · [Subject reduction](../../../formal/Problem5/Work/Q015Reduction.lean) · [Word cancellation](../Q005/round-four/word-spectrum.md)

The same argument bounds these result types for any client whose supplied body reduces to the displayed body. Typing its unreduced subject is a separate sufficiency obligation. For `expandedClient` the exact same target type survives finitely many inverse steps inside W when each step is linear or erases an argument typable in every ambient context, as specified by Q039. The theorem includes steps under binders. [Expansion hypotheses](../../../formal/Problem5/Work/Q039LinearExpansion.lean)

## A hidden demand that normalization loses

For any word w of effect (u,v), take the literal client

    J(w) = λp l x.(λz.x) (w[p,l,x]).

**Exact theorem.** S(J(w)) has type D→E(s,t) in unrestricted Fω iff s=t and s≥u. Every positive instance already has a System F proof. In addition, with B=∀X:*.X, **all** S(J(w)) share the single System F type D→B→B.

For necessity, apply the hypothetical term to a:D and to x:Hˢα after opening α:*. First, the full reduction gives x:Hᵗα, so the rigid-spine calculation above gives s=t. Second, contract the supplying redexes and normalize *only the discarded operand*, before firing the erasing redex. The application (λz.x)(λy₁…yᵥ.x a…a) is still typed. Application and subterm generation type x applied to u copies of a in some extension by fresh kind and term variables. The declaration of x stays Hˢα up to weakening. Its free terminal α rules out u>s at every choice of constructor kinds. This second test inspects a reduct unavailable after erasure.

For sufficiency choose k=s−u. Type the discarded word at H^(v+k)α by the same literal word derivation, then type the erasing application with result Hˢα. For the uniform type, declare x:B, instantiate it at HᵘB when the word requests a seed, and return the original x:B from the other occurrence. This uses x as a hypothesis and requires no closed term of type B. Lean checks the witnesses in `discardTarget` and `discardUniform`, and `discardSimple` supplies the ordinary premise for `positive`. The all-kinds converse above is an ordinary proof.

In particular let w=pᴺ(lᴺx). Here (u,v)=(N,N), including N=0, by `deepEffect`. Every S(J(w)) reduces to λa x.x, yet among the rigid-tail schemes D→E(s,t) exactly the diagonal s=t≥N works. **No bound on the required reserve follows from that normal form alone.** The common type D→B→B proves that failure at a prescribed reserve, even across an unbounded family, does not exclude target typability. The raw N=2 example has nine graph classes and a sole mixed output cycle 7=(6,7); the replay below checks N=0,…,4.

**Why the single mixed cycle persists for all N≥2.** In the simple equations, two adjacent calls to l identify its output with its input, and two adjacent calls to p do the same for p. The middle argument and the common seed connect both endomorphisms to one carrier T. In K, its second abstraction forces T=A→T. In Lₐ, the function operand r:T forces T=type(a)→T, hence A=type(a). This node is both a lambda result and a function operand. For N=2 the graph replay gives every cyclic class. Inserting another call into either run adds one argument-result equation for the already constrained function T→T. Its new result identifies with T, and its new arrow node identifies with the old function class. The remaining term constructors and binder equations are identical. Induction from N=2 leaves the quotient graph unchanged up to renumbering. This graph argument is ordinary; the independent finite replay checks the base and two further sizes.

## Discriminating controls and limits

Set (m,n,i,j)=(2,2,1,1). Under λa, two head contractions expose

    λx. ((1̄ 1̄) (λr.r a)) (((2̄ 2̄) K) x).

The function in the argument contains literal 22K. Lean checks the capture-avoiding contractions and extraction in `expose22K` and `boundary`. Ordinary Curry System F typability in some context is preserved by β-reduction and inherited by subterms. Strengthening removes unused term assumptions for closed 22K; free type parameters can be generalized. The published System F exclusion for 22K therefore excludes this unreduced S(W) in System F. Its Fω typing at D→E(0,3) is checked. The negative 22K premise comes from the literature; `boundary` takes it explicitly. [TLCA Problem 5, p. 1](../../../sources/originals/TLCA5.pdf)

The literal graph has 15 classes. Its only cyclic vertex is 4=(13,4), marked as both lambda result and function operand. The (2,2,2,2) control has 14 classes with 3=(12,3) as its only cyclic vertex. The all-one and all-zero controls have acyclic graphs (17 and 21 classes). For the numeral-pair family, graph membership is asserted only for the listed subjects. Run `PYTHONDONTWRITEBYTECODE=1 python3.11 research/work/Q055/graph.py`. The all-size source proof uses one stream type and does not require this graph shape. [Graph replay](graph.py)

## Next question

For an arbitrary closed ordinary W at the Church-word type, normalize its supplied body with fresh rigid term variables a,x, keeping any eta-short operator cases distinct. If the result is λy₁…yᵥ.x a…a, does **some** k give the original S(W) the type D→E(u+k,v+k)? The rigid-tail argument rules out every other pair in this family. The erased-word control shows why k must depend on the original syntax. A positive answer would cover these clients. A negative answer would still leave other Fω result families available.

One specific test with a shared higher-order binder is to let e=o→o, U=λg z.p(g z), V=λg z.l(g z), and B=λf g z.(f(f g))(g z), where f:e→e and g:e. Take W=λp l x.(λd.(d U (d V p)) x) B. Here B uses its seed both under f and in argument position; it is outside the composition grammar. The [follow-up proof](shared-callback.md) gives d one declaration supporting both nested calls and proves the supplied target judgment at D→E(0,2). TLCA Problem 5 and the unrestricted two-operator question remain open.

## Verification

Lean 4.33.1 built the scoped module. The independent kernel checker replayed it; public axiom readback uses only `propext` and `Quot.sound` where needed. Run from `formal/` with `lake build +Problem5.Work.Q055PushPeel` and `lake env leanchecker Problem5.Work.Q055PushPeel`. The repository infrastructure and existing formal inventory have separate checks, `python3.11 scripts/check.py` and `python3.11 scripts/check_formal.py`. The coordinator owns the shared inventory. Independent mathematical review of the converse is pending.

The all-kinds converses for literal and erased words, including the all-N least reserve, are now kernel-checked. [C135](../../claims/C135.md).
