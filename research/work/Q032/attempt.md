# One shared constructor scheme types the joined callback

5 December 2026, translation research chat. Q032, issue #34. Base `8be5dff234b17ffcd233dd279602d8c41149918c`. Completed in the repository calculi.

## Question and literal subject

Does the same let-bound c admit one Fω declaration at both downstream uses? **Yes.** The exact positive candidate has a target typing with the identity input P=∀X:*.X→X. The two previously proposed declarations could not be used interchangeably. The construction below gives c a third declaration and types the full application. [Earlier open test](../Q022/callbacks/attempt.md) · [Checked module](../../../formal/Problem5/Work/Q032JoinedCallback.lean)

Use I=λx.x, B=λp q z.p(q z), E=λa.I and W=λz.z E. Every let is the unreduced application (λname.body) rhs. Application associates to the left. V is closed.

    V = let b = E in
        let c = λp.B (p b) (b p) in
        let t = λy.c (λz.B (z y) (y z)) in
        let w = λy.B (y c) (c y) in
        λk.B (k t) (w k)

    F[V] = λu h. let v = V in
                  let s = λr.r W in
                  s (s (u (λy.h (y v) (v y))))

The subject is F[V] I. In particular, the term supplied for c occurs once as a let argument. Its occurrences inside t and w refer to that same binder. The named-term replay checks definitional equality with the Lean de Bruijn term. [Literal replay](check_literal.py)

## Positive proof and graph

Let o be a type atom, q=o→o, J=μj.(j→q)→q, K=J→q, and S=μr.K→r. Unfolding J gives K→q. All of b,c,t,w,V have J. Their J-valued abstractions fold a term of type K→q. At c and w the new binder has K. Its call to a J uses ordinary application, and the call in the other direction unfolds J. Inside t, c unfolds to take λz.B (z y) (y z) at K. There z:J, y:K and both calls produce q. In V, k:K consumes t:J, while w:J unfolds to consume k. B composes the two q results.

Take h:q→q→S. The final λy has type K→S. Give u type (K→S)→S, which the supplied I inhabits by folding its own bound input. W:K since z:J can unfold and consume E:K. The shared s:S→S unfolds its argument and applies it to W. Hence F[V] I : (q→q→S)→S. This source proof uses the double-negative cycle J and the output cycle S. [`positiveOperator`, `positiveSubject`](../../../formal/Problem5/Work/Q032JoinedCallback.lean)

The independent signed graph for this exact subject has 27 vertices and root 24. Its cyclic arrows are 6=(23,19), 23=(6,19), and 26=(23,26). All three are both lambda results and function operands. The positive μ certificate replays. The earlier mixed-role filter leaves this case unresolved. [Graph and literal check](check_literal.py)

## Common target scheme

Let Q=P→P and N(T)=T→Q. Write N²(T)=N(N(T)). For unary constructors f:*→*, use

    A(f) = ∀X:*. N(f X)
    L(f) = ∀Z:*. N²(A(f))                 (Z fresh and unused)
    C    = ∀f:(*→*). N²(A(f))
    U    = ∀f:(*→*). N²(L(f))

Let id=λX:*.X and H(g)=λX:*.N(A(g)), with X unused in H(g). Constructor β-conversion gives A(id) ≡ ∀X.N(X) and A(H(g)) ≡ L(g). Write S₁=∀X.N(X). A variable at S₁ has A(f) for every f: open X, instantiate at f X, then generalize X. Likewise a variable at C has L(f) by instantiating at f and adding the fresh vacuous binder. These are Curry rules on the same subjects.

| Shared value | Single declaration | Derivation at arbitrary f |
| --- | --- | --- |
| b | S₁ | E ignores its argument and returns I:Q. |
| c | C | Give p type N(A(f)). In p b use b:A(f). In b p instantiate b:S₁ at the entire type of p. Both calls have Q. B combines them, and generalizing f yields C. |
| t | C | Give y type N(A(f)). Instantiate c at id. It now takes an argument of type N(S₁). Inside that argument z:S₁ consumes y, and z:A(f) serves as y’s input. |
| w | U | Give y type N(L(f)). For y c use c:L(f). For c y instantiate the very same c:C at H(f). Its type converts to N²(L(f)), exactly the arrow that takes y. |
| V | U | Give k type N(L(f)). The earlier t:C supplies L(f) to k. Instantiating w:U at f lets w consume this same k. |

Each row uses one declaration for each earlier variable throughout the term context. In particular the two appearances of c in w can specialize separately. The higher-kinded parameter f lets the captured use name S₁ while the ordinary use names a type that stores an earlier instance. [`joinedTarget` and its four let-binding derivations](../../../formal/Problem5/Work/Q032JoinedCallback.lean)

## Closing the actual application

Set i=H(id), T=L(i) and D=N(T). Give h type Q→Q→D→Q and the last y type D. Two instances of the same v:U suffice.

- For v y, instantiate at i. This gives N²(T), which consumes y:D.
- For y v, instantiate at id to get N²(L(id)). Since A(i) ≡ L(id), this gives N²(A(i)). Generalize a fresh unused variable to obtain L(i)=T.

Thus λy.h (y v) (v y) has D→D→Q. Give u:P and instantiate it at this whole callback type. The supplied W has D: its bound z:T specializes to N²(A(i)) and E has N(A(i)). Hence the same s has ∀Z.(D→Z)→Z, specializing first at D→Q and then at Q. The entire application has type

    (Q→Q→D→Q) → Q.

Lean proves the judgment in empty kind and term contexts. All the let applications are present. Constructor quantifiers range over * and *→* in this witness. No minimality of kind order is asserted. [`operatorAtP`, `targetSubject`](../../../formal/Problem5/Work/Q032JoinedCallback.lean)

## Fixed observer, verification and limits

For the #33 observer O=λk.k I, `observerControl` directly types O F[V] in each calculus at the same result type as F[V] I on that side. No appeal to subject expansion is needed. The original operator contains let redexes, so this use of O does not claim that F[V] meets #33’s β-normal operator restriction. [Fixed-observer theorem](../../../formal/Problem5/Work/Q031FixedObserver.lean)

Run `lake build Problem5.Work.Q032JoinedCallback` and `lake env leanchecker Problem5.Work.Q032JoinedCallback` from `formal/`, then `python3.11 research/work/Q032/check_literal.py` from the repository root. The graph check covers one literal term. The target conclusion is an explicit derivation and uses no search bound.

**Handoff to #24 and #33.** This join is ruled out as a separator. The reusable identity A(H(f))≡L(f) allows one let-bound declaration to act at an ordinary instance and at a stored polymorphic instance. Whether every positive callback join admits such a family remains **UNKNOWN**. One next question is whether a source-typable client can require one occurrence to choose f before two consumers impose incompatible requirements on that same f. This example still allows specialization at each variable occurrence.
