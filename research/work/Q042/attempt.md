# One consumer value suffices for Fω

Q042 · 2026-12-05 · obstruction chat · completed. Base `4b34e8dc858a56ce188299efaff2bc4998066ad1`. [Initial proof outline](proof-outline.md) · [Lean module](../../../formal/Problem5/Work/Q042SingleConsumer.lean)

## Exact question and result

**Proved.** Fix any raw term m, possibly open, any list of path predicates Γ, and one assignment v to the literal subterm and binder sites of m. Assume Q038's `RawLaws Γ m v`. If `Only F m v` holds for some single predicate F, then `Omega.Typable m`. The condition reads the function child of every application, including those below lambdas and inside arguments. It puts no global restriction on lambda types. The target existential allows new types for the free declarations and for the result. See `singleConsumerSites` and its term-level form `singleConsumerTypable`.

A positive source derivation supplies raw assignments by Q038's `sourceEquations` and `rawAssignment`. Q042 requires the common-F property of one such assignment. It therefore rules out a candidate if any qualifying assignment exists. Merely counting the recursive types used in a source proof does not establish that property.

## Proof

Every path predicate F has an input projection D and an output projection C. On a tail p take D(p)=¬F(input::p) and C(p)=F(output::p). Classical double negation proves F=arrow D C. Q038's arrow injectivity makes these the same children at every application. The input cannot be F by `noInputLoop`.

If C≠F, give F the finite role shape `arr store store` and give every other value the shape `store`. Any lambda returning F has input D and output C, both stores. Any function use has the indexed arrow shape. The Q012 role translation then gives a target typing of the original term. This handles terms without applications as well.

If C=F, set U₀=∀X:*.X and Uₙ₊₁=∀X:*.X→Uₙ. Each Uₙ is closed. In every target kind context, give every F-labelled term variable U₀. Allow every other term variable any proper type. The induction synthesizes a target result for every expression. When its label is F, the proof also supplies n with result Uₙ.

- A variable keeps its declaration.
- At a lambda returning F, its input label is D≠F and its body label is F. Open a fresh proper variable X. Give the binder X and weaken every old declaration under X. The body gets some Uₙ. Abstract the term variable and generalize X to obtain Uₙ₊₁. This permits arbitrary captures and reuse of the binder.
- At any other lambda, give its parameter U₀. This satisfies the context condition for either kind of declaration. Return the actual arrow type of the lambda.
- At an application, first synthesize a type T for its literal argument. If the function gets Uₙ₊₁, specialize its outer universal at T and apply to obtain Uₙ. At U₀ specialize at T→U₀ instead. No closed term of type U₀ is needed. This residual construction uses only proper-type polymorphism when started from the bottom declarations.

## Shape of every residual argument

All applications return F and each argument has value D≠F. Thus no argument is itself an application. There is a stronger **projection** restriction: beneath its leading lambdas every argument ends in a variable, possibly a captured one. Otherwise there is a first application reached from D using only output edges of lambdas. Its result is F. Prefixing the edge F→D would give a closed walk through exactly one input. Q038's periodic-path argument excludes it. `residualProjections` checks this statement for every argument in the entire term.

## Actual positive control with two input edges

Use the simultaneous equations F=D→F and D=F→D, represented by the finite positive types

    F = μX.(μY.X→Y)→X       D = μY.F→Y.

Take the literal term λf d.(λu.(f (λx.d)) u) d. With f:F and d:D, the inner projection λx.d folds to D. Unfold f once for the first argument, unfold its result for the second, and fold λu back to F. The final application unfolds that lambda. `exampleSource` types the closed subject at F→D→F. For every valuation of free type indices, `exampleConsumer` proves both semantic equations, F≠D and the one-consumer annotation. `exampleTarget` types the literal in Fω. The displayed derivation genuinely uses both recursive types. It makes no claim that every typing of this control needs them.

## Verification, limits and next question

Build and kernel-replay `Problem5.Work.Q042SingleConsumer` from `formal/`. The proof uses no enumeration or bound on the syntax. Q042 settles the one-consumer question. General positive-to-Fω inclusion remains open: a separator must use at least two distinct consumer values in every semantic assignment. The next test is whether an entire set of consumer labels can share the finite-spine construction under local requirements on the lambda binders and bodies. [Q043 / #45](https://github.com/mhenglein/positive-recursive-types/issues/45)
