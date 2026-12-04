# An exact client test in one fixed Fω environment

**Q012 round three, ordinary proof and partial Lean verification.** Codex
same-term chat, 4 December 2026, base `0c03e052491ea734ef31a8cca2fd3945608e00d0`.
No approach ID is assigned. Universal inclusion and separation remain **UNKNOWN**.
[Issue #14](https://github.com/mhenglein/positive-recursive-types/issues/14) · [Lean module](../../../../formal/Problem5/Work/Q012Clients.lean)

**Result.** To settle #14 it is necessary and sufficient to type all the
closed clients defined below in *one fixed initial environment*. It has no
constructor variables and just one term variable z:P, where P=∀X:*.X→X.
Only the result type and derivation are existential. A negative result still
has to exclude all finite kinds introduced inside the derivation.

## Source clients and target test

Fix R=μp.q→p. A client C is a finite lambda term with distinguished constant
leaves. Take ordinary simple arrow typing with these constant declarations:

- One fold constant has type (q→R)→R.
- For each legal μ type U unfolded by the client, one unfold constant has
  type U→unfold(U). This includes R if needed.

Treat every μ-headed type as a distinct opaque simple atom (up to renaming
its bound variables). Arrow types keep their structure. The simple judgment
has lookup, constant, abstraction and application. Constants can be returned,
partially applied or passed to arbitrary higher-order arguments. A closed
client has no free ordinary term variables. Only finitely many constants occur.
With R as the sole recursive type acted on, exactly two declarations suffice.
The full #14 permits unrelated unfolds and includes their one-way declarations.

Write I=λy.y. Let e(C) replace **every** constant by I. Let s(C,z) replace
each by λy.z y, choosing z fresh and avoiding capture. These are ordinary
pure terms. Term variables, applications and abstractions elsewhere retain
their syntax.

**Fixed-environment test.** For every closed, simply typed client C, is there
a closed proper Fω type A with `[] ; z:P ⊢ s(C,z) : A`?

### Exactness proof

1. **Extract a client.** At a fold or unfold of N in a source proof, replace
   the rule by an application of its designated constant to the extracted N.
   Copy the other three rules. This gives a simple typing with the original
   context and result. In e(C) every inserted operation is now I applied to a
   subterm. Contract those redexes to recover the literal source subject M.
   Lean checks extraction in `extractClient` for `Native`, where each unfold
   carries the well-formedness of its μ type explicitly.
2. **Substitute back into any client.** The positive calculus types the literal
   I at each declared operation type. Under x:q→R fold x and abstract for
   the fold constant. Under x:U unfold x and abstract for an unfold constant.
   Induction on simple typing gives a positive typing of e(C), including
   clients with first-class constants. Its folds all target R. Lean checks
   `substituteIdentities`. The sharing theorem produces a positive W with
   exactly one eligible fold. W reduces to e(C), and e(C) and W have the same
   Fω typings at a fixed environment and result. [Sharing proof](../sharing.md)
3. **Keep a fixed target assignment.** For any Δ, Γ and B, typing e(C):B is
   equivalent to typing s(C,z):B under Δ and Γ extended by z:P. In the forward
   direction, replay the derivation of e(C). At each distinguished identity
   λy.y, replace the lookup of y by z y. If the lookup had type V, instantiate
   z at V and apply it. Replay all original generalizations, instantiations
   and conversions above the lookup. Ordinary unmarked identities stay
   unchanged. The closed scheme P survives every weakening. Lean checks
   `saturatedClient` without a kind bound. Conversely substitute closed I:P
   for z and reduce λy.I y to I at each marked leaf. This uses substitution
   and subject reduction for ordinary Fω. The proof requires no η-conversion
   rule. [BLRU97, §2, theorem 2.18](../../../../sources/originals/BLRU97.pdf)
4. **Close the initial environment.** For closed C, strengthen a target
   typing of e(C) to the empty term context. Fω types have no term-variable
   dependencies. Apply step 3 and generalize each initial constructor variable
   in reverse declaration order. The sole term assumption is the closed P.
   Lean checks this closing step in `closeParameters` and `fixedEnvironment`.
   Thus e(C) has some Fω typing exactly when s(C,z) passes the fixed test.
5. **Both implications for #14.** If inclusion holds, use steps 2 and 4 for
   every closed C. Conversely, close an arbitrary source subject over its
   finite context by leading lambdas, extract its closed client, and use the
   test. Substitute I for z and reduce the inserted identities by steps 3
   and 1. This types the closed abstraction of the **original** M. Recover
   an open typing of M by opening any leading universal binders at fresh
   rigid parameters and inverting each lambda. A lambda typing has an arrow
   below its outer universals. This follows from generation, normalization
   of constructors and the abstraction lemma. [BLRU97, lemmas 2.8 and 2.17](../../../../sources/originals/BLRU97.pdf)

The same proof gives a reduction for the full TLCA question. Allow both
constant directions for each of finitely many legal positive μ types, and
omit the single-fold sharing step. A failing closed client yields **e(C)**
as a separator. In the #14 version one can use W to meet the additional
derivation-shape requirement. Each candidate is compared under both calculi
on its identical subject. The reduction has yet to produce a failing client
or prove that every client passes.

## Why first-class casts need the expanded test

In the following single client the fold constant c has one simple declaration
D=(q→R)→R, and h:D→D→o. The body is `h c c`. Fix a target environment with
distinct rigid proper atoms a,b,o, bottom type ⊥=∀X:*.X, and

```text
h : (a→a) → (⊥→b) → o.
```

The pure term h I I has type o. The first copy returns its input at a.
The second instantiates its input of type ⊥ at b. Lean checks the simple
client, that exact result and the expanded term under one z:P in
`duplicateValueSimple`, `firstClassWitness` and `duplicateValueSaturated`.

**No single inhabited scheme for the bare replacement.** There is no
well-kinded Σ of I such that h z z has this typing with z:Σ in the fixed
environment. Arbitrary higher-kinded quantifiers in Σ are allowed.

- The normal form of Σ is ∀v̄.(A→B). Lambda introduction gives an arrow.
  Generalization adds a binder. Instantiating leading binders cannot remove
  the arrow. Conversion preserves normal form. Open v̄ at fresh parameters
  and invert I, obtaining y:A ⊢ y:B with normal A,B.
- Every arrow available to the bare variable z instantiates this arrow core.
  New generalizations may interleave with instantiations, but the first
  arrow stops the unary rules from changing either side separately. This
  follows by induction on those rules, allowing free constructor parameters
  and composing their capture-avoiding substitutions. Conversion uses the
  unique constructor normal form. The same argument fixes h's two domains.
- One instance must have domain a. Therefore A has a neutral head in the
  generic kind environment. A rigid arrow or universal root survives all
  substitutions. A lookup of y at neutral A can acquire only vacuous
  quantifiers around A. Generalization is fresh for the declaration and
  instantiation can remove only one of those binders. Thus B is A with a
  vacuous prefix. The required instance a→a forces that prefix to be empty.
  Every available arrow of z now has equal sides up to conversion. The
  required arrow ⊥→b has unequal normal forms.

This ordinary exclusion concerns the specified target judgment. Changing h's
declaration can type the bare client. The expanded marker keeps *all* existing
typings of e(C). Related work studies η-expanded retyping functions and type
containment in System F. Here the target is Curry Fω with constructor
β-conversion. [Cretin and Rémy, §2](https://cambium.inria.fr/~remy/coercions/Cretin-Remy%3Acoercions%40popl2012.pdf)

## Handoff

[The uniform-family obstruction](spines.md) rules out one global proof of the
client test. [The two-index construction](iteration.md) proves a positive
fragment supporting higher-order sharing, composition and mixed iteration.
The next obligation is to type a supplied higher-order client that chooses a
step and passes it onward with both its input and output indices. No term or
kind-height enumeration was used.

## Six-S boundary check from #2

Write S=λf g x.f x (g x). The two children of the literal tree
`(S S) (S (S (S S)))` share a closed System F domain. In the following
derivation T,D,E can be any closed proper types. Put B=T→E, C=T→D,
P′=∀α.T→α, H=B→C, A=H→P′ and X=A→H. The common domain is X→A→B.

1. The left child S S has type (X→A→B)→X→A→C by two usual S instances.
2. In the right child's innermost S S, give the operator type
   (P′→C→B)→H→P′→B. In its body f k (h k), use k:P′ directly for f.
   Instantiate k at E for h k. Give the operand type P′→C→B. In its
   body k z (c z), instantiate k at D→E and apply it to z:T and c z:D.
   The application has type H→P′→B.
3. The next S gives A→H→B and the outermost S of the right child gives
   X→A→B, both by the ordinary instance. This types the application and
   its two children in empty contexts. Lean checks both premises with
   T=D=E=∀X.X→X in `sixSInterface`.

The coordinator's unfold-only source explanation also works directly.
Take any valid source type T. Put R=μp.q→p, B=T→R, C=T→q, H=B→C, A=H→B and X=A→H. At the rightmost
S use k:B, c:C, z:T. The result k z:R unfolds to q→R exactly once,
so k z (c z):R. That leaf has B→C→B. Every other S uses its simple
schema and the preceding application calculation with P′ replaced by B.
The mixed case survives this control. [Candidate and independent derivation](https://github.com/mhenglein/positive-recursive-types/issues/2#issuecomment-7425656826)

## Closed application test for #3 and the sibling route

The coordinator's S/K reduction specializes to #14 with one restriction
on its certificates. In the compiled tree an S leaf has its ordinary simple
schema. A K leaf may have a single recursive rule on its returned variable.
Every fold on such a K must target R. Unfolds on K can use any valid μ type.

**Corollary.** Q012 fails if and only if there are closed S/K trees F and U
with certificates at V→W and V under this restriction, such that each child
has a target typing but there is no closed common input type in Fω for
their application. The denial quantifies over all finite kinds. In particular
it cannot follow from a fixed-context obstruction in this note.

For the forward direction close the source separator and compile its
derivation. Bracketing uses plain S and K. Compiling each cast into (S K) K
copies its direction and recursive type to exactly one returned variable.
The resulting closed tree reduces to the source closure, hence fails in
Fω. Descending to a smallest failing application preserves both restricted
source certificates. The closed-interface lemma supplies the target criterion.
Conversely F U has a positive derivation with all folds at R. The target
application rule and closed-interface lemma exclude any typing of F U.
The sharing wrapper turns F U into an eligible one-fold subject that reduces
to F U. Subject reduction rules out all typings of the wrapper.

This gives a specific next test for a mixed candidate. Recover its two
closed child certificates, check that all folds target R, then establish
a shared target domain or prove the sets of domains disjoint. A single
such domain invalidates that candidate. A source derivation with only
one direction of cast also eliminates it by C001/C003. The six-S control
above passes both elimination tests. The separate graph criterion under
review would additionally require a cycle entirely among types of lambdas
that also occur in function position. This corollary uses only the
closed S/K reduction and the earlier sharing theorem.
[Reviewed reduction at its commit](https://github.com/mhenglein/positive-recursive-types/blob/52c8e1cdbff924e502492291a5d353ec0838e780/research/work/Q001/closed-applications/proof.md) · [Sharing proof](../sharing.md) · [Graph review](https://github.com/mhenglein/positive-recursive-types/issues/2#issuecomment-7425715175)

## Verification boundary

The module compiled directly with `lake env lean Problem5/Work/Q012Clients.lean`.
The targeted build and `lake env leanchecker Problem5.Work.Q012Clients`
replayed it. Axiom readback on all twelve public theorems reported
`propext`. Only `saturatedClient`, `fixedEnvironment` and
`duplicateValueSaturated` also reported `Quot.sound`. The all-client
equivalence uses ordinary metatheory in the directions indicated above.
The two impossibility proofs and the induction on numeral application trees
are ordinary proofs. No exhaustive search is claimed here.
