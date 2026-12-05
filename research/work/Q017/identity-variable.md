# Bare identity variables and saturated calls

5 December 2026, same-term research chat. Q017, [issue #19](https://github.com/mhenglein/positive-recursive-types/issues/19).
**Proved in Lean** using the repository's full Curry Fω judgment and constructor β-conversion.
[Proof module](../../../formal/Problem5/Work/Q017IdentityTypes.lean) · [Constructor confluence at its commit](https://github.com/mhenglein/positive-recursive-types/blob/a188b03e7d1710f81f70f72fc57c28fccdb4e0f6/formal/Problem5/Work/Q006Confluence.lean)

## Exact judgments

Put P=∀X:*.X→X. Fix any well-formed kind and term contexts Δ,Γ, with
Γ(z)=P. For any proper types A,B and any pure term U,

1. Δ;Γ ⊢ z:A→B **iff** A and B are constructor-convertible.
2. For any proper T, Δ;Γ ⊢ z U:T **iff** Δ;Γ ⊢ U:T. The term U may contain z.

For the second variable theorem, let Γ(x)=S, with S proper and having no
constructor-convertible form headed by ∀. Then Δ;Γ ⊢ x:T **iff** T is
constructor-convertible to ∀α₁:k₁ … αₙ:kₙ.S for some n≥0. All displayed
binders are fresh and vacuous in S. Each kᵢ can be any finite kind.
This covers every arrow type and every constructor variable applied to any
number of arguments. The arguments themselves need not be normal. In
particular it covers a β-normal proper type with rigid non-universal head.

## Why the arrow endpoints must agree

Use the following invariant on a typing of z. Up to conversion, the type
has a prefix of universal binders over a square arrow C→C. The prefix
here may bind variables of C. Lookup at P satisfies the invariant. Adding
a universal binder preserves it. Substituting a constructor for a binder
also preserves it because the same substitution acts on both copies of C.

For the instantiation rule, its premise exposes an outer universal. Strip
that binder before using substitution. Constructor confluence rules out
a universal convertible to an arrow and identifies the bodies of two
convertible universals. This argument handles arbitrary intermediate
conversion steps, including β-expanded intermediate types. If the final
type is an arrow A→B, the prefix must be empty at its arrow core.
Arrow injectivity gives C convertible to A and to B. In reverse, instantiate
the original z:P at A, then convert its codomain to B. The proof uses no
bound on kinds or on the length of the typing derivation. See `markerArrow`.

For a saturated call z U, invert its typing while retaining outer
generalization, instantiation and conversion steps. At the application,
the operator has type A→B, so the argument typing at A converts to B.
Reapply the retained rules. Under constructor generalization the declaration
of z is still P because P is closed. For insertion, instantiate z at the
actual type T of U. The resulting biconditional `saturatedMarker` keeps
the same context and result type in both directions. It uses no term
reduction or subject-reduction premise.

## Why rigid heads allow only vacuous binders

At lookup, use an empty prefix over S. Generalization adds a fresh binder
and weakens all old declarations and the original S under it. Weakening
preserves the no-universal-head hypothesis: any conversion to a universal
after weakening could be substituted back to give one before weakening.
At an instantiation, the induction hypothesis gives a prefix over S. The
prefix cannot be empty, since the premise has an exposed universal. Its
first binder has the same kind as the instantiation binder and the two
bodies are convertible by confluence. Substitution removes this one
vacuous binder, leaving the rest and S. Conversion composes. Conversely,
start at lookup, introduce the listed fresh binders, and convert to T.
See `rigidVariable`.

For a neutral constructor head, parallel β-reduction keeps it neutral.
Reduction from a universal keeps that outer universal. The common-reduct
theorem therefore excludes conversion between the two. For arrows the
corresponding disjointness is already in Q006. These facts justify the
syntactic sufficient conditions (`neutralNoUniversal`, `arrowNoUniversal`).

## Control and use in #21

Let I=λx.x and ⊥=∀X:*.X. The literal I has type ⊥→(P→P) in empty
contexts: under x:⊥, instantiate x at P→P and abstract it. A bare z:P
cannot take this arrow type, since ⊥ and P→P have disjoint constructor
heads. `literalControl` checks both judgments. The rigid-head hypothesis
also matters: an assumption x:⊥ can return any proper T.

Each reference to a marker in a Q019 painted call occurs as z U. The
second theorem permits local removal of that call at its existing
result type. This result concerns typings in the environment containing
the declaration z:P. Removing the surrounding marker binders and the
outer result eraser in the complete Q019 test has its own proof obligations.
No general characterization of all closed types of I, or solution to
TLCA Problem 5, follows here.
[Fixed test construction](../Q019/proof.md)

The targeted Lake build and kernel replay passed. Axiom readback for all
six public theorems reports only `propext` and `Quot.sound`. The proof
uses the released constructor inversion API from #7. There was no finite
syntax or kind search.
