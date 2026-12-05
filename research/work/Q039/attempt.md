# Linear β expansion at the prescribed Fω type

Q039, issue #41. Translation chat, 5 December 2026. Base `44e5753242c5ceabba426543be8e817f098c7244`. Completed proof, pending independent review. [Proof outline](proof-outline.md) · [Lean module](../../../formal/Problem5/Work/Q039LinearExpansion.lean)

## Exact question and results

Write E = (λx.b) u and C = b[u/x], with capture-avoiding substitution. Count free occurrences of the designated x in b, passing through inner binders. Δ ranges over lists of finite Fω kinds, Γ over lists of term-variable declarations, T over constructor types. The rules are Curry-style, with implicit generalization, instantiation and constructor β conversion. The terms E and C are literal subjects. [Target rules](../../../formal/Problem5/Omega.lean) · [Substitution and full β](../../../formal/Problem5/Work/Q013.lean)

| Occurrences of x | Statement proved |
|---|---|
| One | Δ;Γ ⊢ C:T implies Δ;Γ ⊢ E:T for arbitrary u. The same implication holds below any number of applications or lambdas. In well-kinded Γ subject reduction gives the converse. |
| Zero, prescribed judgment | In well-kinded Γ, Δ;Γ ⊢ E:T iff Δ;Γ ⊢ C:T and Δ;Γ ⊢ u:A for some A. A closed, independently typable u supplies this second premise in every local environment, including below binders. |
| Zero, existential typing at the root | E is typable iff C and u are each typable, even if u is open and the input typings have different environments. |
| Two | The literal one-step contractum of Urzyczyn's published Fω-untypable term has a System F derivation. The supplied argument is closed and typable. |

The first three rows are kernel theorems. For the last row the positive derivations and literal β step are kernel theorems. The all-types exclusion of the expanded subject uses the separately identified published result.

## Reconstructing one use

The proof takes the actual derivation of C:T. It factors out a single judgment for u and a reconstruction for b:T. More precisely, let s be a simultaneous term substitution that renames every variable except i. From Δ;Γ ⊢ b[s]:T with one occurrence of i, extract A and Δ;Γ ⊢ s(i):A. Given any new context that agrees with Γ at each renamed variable, a derivation of i:A there suffices to rebuild b:T. This last premise permits a polymorphic declaration for i. [`extractOne`, `linearExpansion`](../../../formal/Problem5/Work/Q039LinearExpansion.lean)

- At the distinguished variable, take the type and derivation at that occurrence. At an application, exactly one premise contains the occurrence. Transport the untouched premise by its zero-use derivation and rebuild the other.
- At a term lambda, the inserted argument has been shifted by one index. Invert this renaming on its typing to drop the local declaration, retaining every ambient free variable. Weaken the reconstruction premise under the same lambda.
- At generalization over a fresh constructor α:k, the extracted type can be A(α). Give the argument the type ∀α:k.A(α) outside. Under the rebuilt generalization, shift the context and instantiate the distinguished variable at the fresh α. Repeating this step handles arbitrary interleavings and whole telescopes. Instantiation and conversion reapply their original constructor evidence.
- At the root, declare x:A, apply the reconstruction to the variable rule, abstract x, and apply the result to u. The original Δ, Γ and T are unchanged. For a surrounding context, induction on its typing replays the original application, lambda and constructor rules, including any fresh kind binders. [`freshUniversal`](../../../formal/Problem5/Work/IdentitySpectrum.lean) · [`compatibleExpansion`, `compatibleIff`](../../../formal/Problem5/Work/Q039LinearExpansion.lean)

## Exactly what erasure needs

At zero uses the same context transport rebuilds b without looking at x. Abstract at any available type of u and apply. Conversely, strip the target application judgment to its argument. Under a generalization, generalize the argument at the same kind on the way out. Subject reduction supplies the judgment for C. A closed typable u can first be typed in empty contexts, then weakened into the local contexts. [`erasingIff`, `closedArgument`](../../../formal/Problem5/Work/Q039LinearExpansion.lean)

For existential typing at the root, independently type C and u. Give all their free term variables ⊥ = ∀X:*.X in one context long enough for both derivations. Each former variable use instantiates ⊥ to its old proper type. Each local lambda retains its declaration. Generalize each ambient kind variable since the shared context contains only the closed type ⊥. Now both judgments use the empty kind context and the same term context. Apply exact erasing expansion. This construction may change the result type and the free-variable declarations. [`replaceByBottom`, `erasingTypableIff`](../../../formal/Problem5/Work/Q039LinearExpansion.lean)

**Checked failure under capture.** Put I = λv.v and W = λx y.x x. In the closed term (λy.(λx.I)(y y)) W, contract the inner erasing redex. The result (λy.I) W types, since W types. The erased expression y y also types independently at P = ∀X.X→X with y:P. Yet the original closed term has no Fω typing. Its outer contraction gives (λx.I)(W W). A typing would assign W W some type in that same environment. Q028 excludes every such typing because W W β-reduces to arbitrarily many leading lambdas. This refutes the unrestricted contextual rule for independently typable open arguments. The example supplies no positive separator. [`Control.openEraseControl`](../../../formal/Problem5/Work/Q039LinearExpansion.lean) · [`pairUntypable`](../../../formal/Problem5/Work/Q028PrefixObstruction.lean)

## The two-use control

Use D = λo.(o o) o, T = λf s.f s, J = λq g.g q, with only h free. The published subject U is (λr.h (r T) (r J)) D. Its outer contraction is h (D T) (D J). KW-FSD §4.2, preprint p. 11, explicitly identifies this literal U as Fω-untypable and attributes the result to Urzyczyn. [KW-FSD](../../../sources/originals/KW-FSD.pdf) · [Q005 source cross-check](../Q005/third-argument.md)

Here are the instantiations for its contractum. Write E(X)=X→X, F(X,Y)=X→(X→Y)→Y, P=∀X.X→X, A=E(E(P)), B=F(P,P), and C=(B→P)→P. Give h the declaration A→C→P.

- In D T, bind o at ∀X.E(E(X)), inhabited by T. Instantiate the three occurrences of o from left to right at A, E(P), P. The two applications yield A.
- In D J, bind o at ∀X Y.F(X,Y), inhabited by J. Use (B,C), (P,P), (B,P) for the three occurrences. The first application takes a B, and the second takes a B→C, yielding C.
- The contractum has type P. Q005 separately gives D:P→P. Lean checks r occurs twice, the subject equality, and the one-step β reduction. A typing of the expanded U would contradict the cited published exclusion. No source-positive hypothesis enters this test. [`Control.kwControl`, `Control.nonlinearFailure`](../../../formal/Problem5/Work/Q039LinearExpansion.lean) · [`tripleType`](../../../formal/Problem5/Work/Q005.lean)

## Smallest separators

Measure raw size by one node per variable, abstraction or application. A separator has some valid positive typing and no Fω typing under any well-kinded context. Minimize across all such raw terms, including open ones. If any exists, well-ordering gives a minimum. No strong normalization assumption is needed.

1. Positive subject reduction holds in the repository's fold/unfold calculus for every compatible β step, preserving the exact source judgment. To invert the abstraction, follow the finite chain of head unfoldings to the requested arrow. At a fold, remove its leading unfolding. At an unfold, prepend one. A lambda exposes its actual domain and body at that arrow. Ordinary simultaneous substitution then contracts the redex.
2. A β-normal expression in an all-⊥ context has a target typing. A neutral expression there takes any proper type. At a variable instantiate ⊥. At a neutral application, type its argument and request the arrow to the desired result from its head. At a lambda, add another ⊥ declaration. A positive derivation supplies a finite scope for the free indices. Thus every separator has some redex.
3. A one-use contraction removes exactly three nodes, the application, binder and bound variable. It preserves separation even under arbitrary binders by exact backward target transport and forward positive subject reduction. The same argument shrinks a zero-use site when its argument types in all local environments.
4. At a site of a smallest separator the argument is a smaller positive subterm, so it has some Fω typing by minimality. If the argument is closed, this typing suffices wherever the site occurs. At the root, it also suffices for open arguments by the common ⊥ construction.

**Proved classification.** For every literal one-hole term context K and least-size separator K[(λx.b)u], either x occurs at least twice in b, or x occurs zero times, u is open at the site, and K is a proper context. In particular a root redex must duplicate. If all erased arguments are closed, every redex of such a smallest separator must duplicate. The unconditional claim that every redex of a smallest separator duplicates remains **UNKNOWN**. The capture control defeats a candidate target lemma for that claim. Whether positivity can remove the outstanding case stays open. [`Source.reduction`, `existsMinimal`, `separatorHasRedex`, `minimalRedex`](../../../formal/Problem5/Work/Q039LinearExpansion.lean)

## Handoff and next test

For #33 and the fixed-observer route, a one-use contraction can be replayed in either direction through an arbitrary context at the prescribed target type. The argument may be open and the occurrence may lie under constructor generalization of any finite kind. A tool can therefore discard a larger candidate when it contracts one such site, provided it uses raw size and capture-avoiding substitution. None of the results decide whether a separator exists. They apply to the project's specified Curry and positive judgments; the project's source-correspondence obligation remains in force. [Fixed observer](../../questions/Q031.md) · [Approved problem](../../problem.md)

**Next question.** Can a smallest *positive* separator contain a proper erasing redex whose argument must use a declaration fixed by a surrounding lambda that is itself consumed? The global ⊥ construction resolves the root. The W control tests why the prescribed local declaration matters under a binder. No enumeration or search bound enters the proofs.

## Reproduction

From the repository root run `python3.11 scripts/check.py` and `python3.11 scripts/check_formal.py`. From `formal/` run `lake build Problem5.Work.Q039LinearExpansion` and `lake env leanchecker Problem5.Work.Q039LinearExpansion` to check this work module outside the shared inventory. Import it and run `#print axioms` on its 19 public theorems. The readback for `linearExpansion` and `compatibleExpansion` is `[propext, Quot.sound]`; for `Source.reduction` it is `[propext]`. The size-minimum classification also uses `Classical.choice`. The published exclusion is an explicit premise of `Control.nonlinearFailure`. The SHA-256 of the checked KW-FSD PDF is `fc2c4f4c5aac052bef8f4f75512090ef36f2a0a6490469ba11f00960e90bf514`.
