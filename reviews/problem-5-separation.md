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
