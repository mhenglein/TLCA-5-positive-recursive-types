# Verification of the Problem 5 separation

## Statement and source

The target imported by [Solution.lean](../formal/Problem5/Solution.lean) is the original `∃ m, Positive.Typable m ∧ ¬ Omega.Typable m`. The negative side excludes every kind context, every well-formed term context, and every result type. The subject is closed and its named spelling gives the same term in every surrounding environment. There are 28 syntax nodes. The positive derivation uses exactly the output recursion R=μX.o→X. A second proof uses named positive types and the two term-preserving rules printed on the original TLCA sheet. [Original sheet](../sources/originals/TLCA5.pdf) · [Witness proofs](../formal/Problem5/Work/Q109Witness.lean)

KRTU99 §3.1 and ASFP13 §4, Figs. 1–3, specify the relevant Curry calculus. The forward translation of named assignments includes both constructor binder forms, α-renaming, capture-free substitution, constructor β and arbitrary finite kinds. Each implicit type rule preserves the raw term. A reverse translation is unnecessary for transporting an impossibility. [Source comparison](../research/work/Q006/normal-assignment/result.md)

## Proof obligations checked

- Invert the application while it still binds f. The callback deriving its domain and both actual call sites use the same f declaration. Generalizing above a call only weakens the ambient context. Each real supplier may have its own instantiation.
- Expose one parameter g in the captured lambda. Universal elimination can only instantiate the leading quantifiers. Under substitution the eventual arrow input is still an instance of that same parameter. The output and seed have no type restrictions.
- For a generic type with zero right-spine length, distinguish an ambient terminal head from a head bound by a universal. The former cannot support a call of g in the generic body. The latter stays at length zero at K, whose two leading lambdas need length at least two.
- At a genuine arrow, preserve the whole prefix when opening fresh constructor variables. Input and output use different head partitions because polymorphic outputs can be instantiated after a call. The four products of these partitions are exhaustive. Each yields a contradiction.
- The one shortening step is an expansion-safe contraction of K on a parameter used exactly once. The duplicating f redex is preserved. On the supplied Church-word version the direction of β subject reduction is from a hypothetical typing to the retained redex.

## Reproduction

Direct readback at the proof commit `c3ead0376f37ca9aebbf213e669d174867258b5d` gave `Problem5.Solution.separation : Problem5.Target.Separation`. Lean 4.33.1 checked the module, and `leanchecker` replayed it. `#print axioms` for the existential theorem and the named negative theorem reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The graph check separately compared its input to the Lean term by reflexivity and checked every vertex. [Commands](../research/work/Q109/unequal-gaps/separation.md) · [CI](https://github.com/mhenglein/positive-recursive-types/actions)

## Integrated replay and review

The [first verification receipt](https://github.com/mhenglein/positive-recursive-types/blob/aa25e63f710578598d8574c80d2630f3f9e86c62/results/problem-5-separation.json) records a clean clone of the first integrated solution, revision `55fa3d61ce62e64aee808d738212f4a0bb5561e7`. All four registered experiments, 36 repository tests and 1,758 theorem axiom audits passed. Lean's kernel replayed the modules, and both hosted checks passed on that revision. [Hosted Lean job](https://github.com/mhenglein/positive-recursive-types/actions/runs/47687750190) · [Hosted research job](https://github.com/mhenglein/positive-recursive-types/actions/runs/47687750134)

A separate reviewer read the shared-origin proof, all four endpoint cases, the zero-spine dichotomy, the linear expansion and the named bridge. They independently built and kernel-replayed the solution and its ingredients and ran the graph script. Their first check of the scoped proof branch predated the integrator’s audit and claim records. The public integrated revision above includes all three. The reviewer also asked for an explicit structural-weakening rule in the named presentation. The final named assignment includes fresh term and kind weakening and translates both by the generalized lookup theorem `assignmentAt`.

A second reviewer checked the zero-spine argument and the four cases for a genuine arrow. Their separately built version of the shared-declaration theorem passed a clean reproduction and kernel replay. The maintained proof and the review agree on the two suppliers’ ability to choose independent substitutions. [Reviewer’s proof and handoff](https://github.com/mhenglein/positive-recursive-types/blob/ca5eeee7b4a209a84cd13d249acff228f2004e67/research/work/Q109/telescope-views/result.md)

The one-fold corollary uses the pre-existing `Q012.OneFold` relation, which counts the single eligible fold by construction. The explicit reduction is for the actual expanded subject. Fω subject reduction is used only towards the untypable 28-node witness. [One-fold certificate](../formal/Problem5/Work/Q109OneFold.lean)

The full replay of revision `aa25e63f710578598d8574c80d2630f3f9e86c62` includes the strengthened named assignment and the one-fold corollary. All 1,763 audited declarations, 36 tests and four experiments passed. The source comparison reviewer also checked the unshaded Fω rules in ASFP13 against the strengthened named assignment. [Final proof receipt](../results/problem-5-separation.json) · [Hosted Lean job](https://github.com/mhenglein/positive-recursive-types/actions/runs/47688894684) · [Hosted research job](https://github.com/mhenglein/positive-recursive-types/actions/runs/47688894932)
