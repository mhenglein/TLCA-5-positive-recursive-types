# Multiple consumer labels in Curry System F

Q043 · 2026-12-05 · obstruction chat · completed. Base `d07d9b14664b31f4e50bd7f2b86670d9f1ec0376`. [Initial outline](proof-outline.md) · [Lean module](../../../../formal/Problem5/Work/Q043ConsumerSets.lean)

## Exact result

**Proved at all sizes.** Give the occurrences and binders of a literal lambda term labels from any type V. Each variable occurrence uses its declaration's label. Choose a subset S of V. Every applied function must have a label in S. At every lambda with result in S, the binder must have a label outside S and the body a label inside S. Then the *same term* is typable in Curry System F. The hypotheses and theorem apply to open terms as well. They require neither source positivity nor finiteness of V.

More precisely, `synthesize` works in any kind context and with any assignment of proper System F types to the unselected term declarations. Each selected declaration gets bottom, ∀X.X. It returns a proper System F type and a derivation in those target contexts. If the result label belongs to S, the result has one of the closed types U₀=∀X.X and Uₙ₊₁=∀X.X→Uₙ. For an annotation under context Γ, `systemFTyping` gives a closed result type in the empty kind context, assigning bottom to every entry of Γ. For Γ empty this is a closed System F judgment. `embed` translates each typing rule to the repository's Fω rules. The `Proper` and `SystemF` judgments restrict every argument of type instantiation to variables of proper kind, arrows and proper-type universals.

## Construction

At a selected lambda, choose a fresh proper type variable X for its binder. Membership puts that binder outside S, so this choice respects the input assignment. Weaken all captured types under X. The body belongs to S, hence receives a closed Uₙ. Abstract the term binder and generalize X to obtain Uₙ₊₁. At an unselected lambda, put bottom on its binder, preserving the input assignment in either membership case. Return the body's actual arrow type.

At an application, the function label belongs to S. Derive an independent type T for the argument under the same declarations. If the function has Uₙ₊₁, instantiate its quantifier at T and apply. The result is Uₙ. If it has U₀, instantiate at T→U₀ instead. The application can return that spine even when its result label is outside S. No inhabitedness assumption on bottom or value restriction is needed. Each variable reads one target declaration at all its occurrences.

## Interface for a graph or a semantic assignment

`Incidence edges producer consumer Γ m a` gives a derivation over the literal syntax. Each lambda has a producer vertex whose outgoing pair is its binder and body. Each application has a consumer vertex whose ordered children are its argument and result. In both rules the actual vertices and variable lookups must agree. `Admissible edges producer consumer S` puts every consumer vertex into S and checks the binder/body conditions at each selected producer. `graphSystemF` turns those two witnesses into the literal System F judgment. For an existing Q038 semantic assignment, `fromSites` takes its raw laws and the corresponding occurrence-level conditions.

The least candidate set is `Required`. Start at all consumers. From a required producer follow its output. `admissibleIff` proves that a suitable S exists exactly when **no required producer has a required input** at its arrow entry. Necessity uses induction to put every required vertex in any admissible S. For sufficiency use Required itself. These two closure lemmas use no axioms. The finite executable that constructs the graph and tests this condition is a separate coordinator deliverable.

## Two consumers are genuinely needed

Take the closed M=λf g b.((f g) (g b)) (λz.g z). The checked graph uses two selected labels F and G, with F=G→F and G=B→G. The last argument produces G. Its binder has label B outside S, and its body has label G in S. The directly annotated f has label F. The three outer lambdas produce unselected vertices. `Control.incidence`, `Control.admissible` and `Control.typed` give the exact graph and closed System F certificate.

The literal also has the finite positive source typing F→G→B→F, where B is a free type atom, G=μY.B→Y and F=μX.G→X. The positive derivation folds the last argument at G and unfolds the streams at their applications. `positiveControl` checks it in the empty term context.

**This subject exceeds Q042's single-consumer hypothesis under every semantic retyping.** Its subterm (f g) (g b) uses the same g as an argument and as an applied function. If all function labels were A, the first use would give g the input of A, while the second would give g the value A itself. This contradicts Q038's all-input-path lemma. `sharedArgumentConflict` proves this for any occurrence of (p x) (x u) at the indicated syntax; `noSingleControl` applies it to M in arbitrary contexts.

## Verification and open scope

Build and kernel-replay both `Problem5.Work.Q042SingleConsumer` and `Problem5.Work.Q043ConsumerSets` in `formal/`. The sole Q042 change makes the existing substitution lemma `spineSub` public. The construction, graph contract, least-set equivalence and controls are formal proofs. Only standard Lean axioms occur in the public theorem readbacks.

For a prospective separator, every sound labelling of its syntax must lack an admissible set. A conflict in one graph rules out that graph's certificate. It does not establish Fω untypability. The next question is which target typings still work when a required producer receives a required input. The positive-to-Fω inclusion remains open in general.
