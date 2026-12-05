# Q022 · A forbidden identity input and a family of observing callbacks

5 December 2026. Same-term translation chat, #24. Base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`. Completed special case. Full separation is **UNKNOWN**.

## Exact question and results

Can a positive operator force the literal identity I = λx.x to return Q from an input A→Q in every target typing? The constructor A and the shared answer Q may differ between typings.

**Proved obstruction.** For all A,Q in every kind context Δ, there is no target derivation of Δ;∅ ⊢ I : (A→Q)→Q. Normalize both constructors. An arrow input is rigid, meaning conversion cannot expose a leading universal there. Q017 proves that the only normal outputs of I at such an input add vacuous universal binders. Count one node per constructor, ignoring kinds and de Bruijn indices. Renaming preserves this count. Adding k vacuous binders increases it by k. The normal input A′→Q′ already contains strictly more nodes than Q′. This also excludes any normal rigid input that is larger than the normal output. [Lean proof](../../../../formal/Problem5/Work/Q022Callbacks.lean) · [Rigid variable theorem](../../../../formal/Problem5/Work/Q017IdentityTypes.lean)

**Sufficient condition for separation.** Suppose F is closed. For *every* empty-context typing F:U→V, require a derivation x:U ⊢ x:(A→Q)→Q for *some* A,Q. Then F I has no Fω typing. Indeed, a typing of F I gives a shared closed U by Q001. Applying λx.x at U→((A→Q)→Q) to I:U and contracting once violates the obstruction at the same type. This criterion allows polymorphic U and includes instantiation and conversion of x. A positive typing of F I would then finish the separation argument. [`ForcesContraction` and `excludesApplication`](../../../../formal/Problem5/Work/Q022Callbacks.lean) · [Closed-interface theorem](../../../../formal/Problem5/Work/Q001Basis.lean)

**Ruled out as witnesses.** Every operator below accepts I at P = ∀X.X→X. Its positive derivation supplies I at precisely the forbidden source analogue. The result covers finite circuits of arbitrary size, repeated uses of supplied callbacks, and two nested binders that observe each other in both directions. [`everyApplication` and `Source.everyPositiveApplication`](../../../../formal/Problem5/Work/Q022Callbacks.lean)

## Literal terms and quantified class

Application associates to the left. Each `let t=e in b` abbreviates the unreduced application `(λt.b) e`. Put B = λp q z.p(q z), E = λa.I and W = λz.z E.

An observation D(y;v₁,…,vₙ) is any finite binary tree. Each leaf is y vᵢ or vᵢ y, and an internal node with children l,r is B l r. One circuit value is E, a reference to an earlier value, a callback λy.D(y;v₁,…,vₙ), or a let binding a circuit value for use in a later circuit value. A further value constructor permits capture. For any two observations L,R on one earlier variable it is

    let b = E in let c = λt.L(t;b) in λy.c (λz.R(z;y)).

In particular, R can contain both z y and y z arbitrarily many times. The result can itself be let-bound, shared and used on either side of another call. For every closed circuit V, the literal subject is F[V] I, with

    F[V] = λu h. let v = V in
                 let s = λr.r W in
                 s (s (u (λy.h (y v) (v y)))).

The same y and the same supplied v occur in both calls. The two uses of s also share one binder.

## Positive derivation

Let o be an atom, q=o→o, J=μj.(j→q)→q and K=J→q. Unfolding J gives K→q. Every circuit value takes J. In an observation y:K and vᵢ:J derive y vᵢ:q and vᵢ y:q, the latter by unfolding vᵢ. B:q→q→q composes the answers. Fold λy.D back to J. Ordinary application and abstraction type each let. In the capture constructor c:J accepts λz.R:K. Inside R the captured y:K and the new z:J can apply to one another.

Set S=μr.K→r. Under h:q→q→S the final callback has type K→S, and W:K since its z:J consumes E:K. Give u type (K→S)→S. Each use of s:S→S unfolds its input and applies it to W. The supplied I has u’s type by folding its bound input. Thus the whole closed application has type (q→q→S)→S. This source proof uses two recursive types. K contains the independent double-negative cycle J. [`Source` derivations](../../../../formal/Problem5/Work/Q022Callbacks.lean)

## Target derivation

Write Q=P→P, N(T)=T→Q and Sₖ=∀X.Nᵏ(X), with S₀=∀X.X. A declaration at Sⱼ can take Nᵏ(T) for every k≥j by specializing at Nᵏ⁻ʲ(T). Q is closed. The types use only kind-* quantifiers.

- E has S₁. For λy.D let k be the largest rank of a referenced value. Open a fresh X and set y:Nᵏ⁺¹(X). In y vᵢ specialize vᵢ to Nᵏ(X). In vᵢ y specialize it to Nᵏ⁺²(X). Both results have Q. Compose answers with B and generalize to Sₖ₊₂. A let stores the computed scheme once, regardless of how often the body uses it.
- For capture, b:S₁ and **c:(S₁→Q)→Q**. Its input t:S₁→Q can consume b. Conversely b specializes at the whole type of t to consume t. For the output λy, open X and take y:N²(X). Give the inner z:S₁. It accepts y by instantiation at N²(X), and it serves as y’s argument by instantiation at X. The inner λz therefore supplies exactly the input c expects. This yields S₃ for the outer λy. The proof works for *any* supplied term at S₁. [`captureTyping` and `callbackTyping`](../../../../formal/Problem5/Work/Q022Callbacks.lean)
- For final rank m put D=Nᵐ⁺³(P). The literal W has D. Its z takes Nᵐ⁺¹(P), inhabited by E. Set h:Q→Q→D→Q and y:D. Specialize v:Sₘ to Nᵐ⁺²(P) as an argument and to Nᵐ⁺⁴(P) as a function. The callback then has D→D→Q. The shared s has ∀Z.(D→Z)→Z. Set Z first to D→Q, then to Q. The single u:P specializes at D→D→Q. Consequently F[V] I has (Q→Q→D→Q)→Q before any subject reduction.

C013 already assigns towers to alternating variable-call graphs and to a unary sequence of closed suppliers. Here the supplied values are whole circuits. Each new value may observe an arbitrary set of earlier values in either direction. The capture constructor also changes the intermediate callback’s domain to let the inner binder itself be polymorphic. [C013 and earlier supplier theorem](../../Q005/round-three/alternating-applications.md) · [C029 ignored-binder control](../../../claims/C029.md)

## Finite checks

Run `PYTHONDONTWRITEBYTECODE=1 python3.11 research/work/Q022/callbacks/check_graphs.py`. The replay builds named pure terms independently of Lean and converts them to de Bruijn terms for Q004. It tests the seed and all 36 capture seeds with one or two ordered leaves in each observation. For each of those 37 starts, it tests all zero-, one- and two-row circuits using one or two ordered leaves per row and every available reference. The last row supplies V. All **4,699** terms were positive recursive and survived the mixed-role filter. Final ranks 1, 3, 5 and 7 occurred 1, 78, 1,596 and 3,024 times.

For the representative, both capture observations use both directions. The next two rows observe the seed twice, then use the seed and the newly constructed callback. Q004 produces 29 nodes with root 26. Its cyclic arrows are 15=(25,21), 25=(15,21) and 28=(25,28). All three are both lambda results and function operands. The independent finite μ-certificate verifier passed on this representative. The universal source and target proofs cover all finite circuits in the grammar. [Bounded replay](check_graphs.py) · [Source graph checker](../../Q004/signed_graph.py)

## Handoff for #19, #16 and the next contributor

**Inference.** To use the shared-answer obstruction, identify a derivation from *every* possible input declaration to a forbidden instance. A callback’s principal positive graph and one failed target scheme leave this obligation open. The root in the circuits above has the explicit alternative P. The simple-domain, one-stream class on #16 remains open.

**Next test.** Share the *same* c in two uses that separately admit different certificates. With b=E, let c=λt.B (t b) (b t), t=λy.c (λz.B (z y) (y z)), w=λy.B (y c) (c y), and V=λk.B (k t) (w k), all let-bound. Use this V in the displayed F[V] I. The positive proof assigns b,c,t,w,V:J. The two displayed target constructions would like c:S₃ for the ordinary route and c:(S₁→Q)→Q for capture. Directly instantiating S₃ to the latter would require an arrow to equal S₁, a universal. Does a *single different declaration* of c type both downstream uses? The unrestricted target verdict for that joined circuit is **UNKNOWN**.
