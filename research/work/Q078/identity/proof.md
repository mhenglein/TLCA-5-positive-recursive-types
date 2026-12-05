# A shared identity at a selected redex

**Proved.** Let `M = C[(λx.b) I]`, where `I = λv.v`. Suppose M has a closed positive typing, its principal producer graph has at most two conflicting heads, and the displayed occurrence of I is selected. Then M has a strict Curry System F typing in empty contexts. The body b and the one-hole term context C are arbitrary. The same assumptions also type the displayed open redex with every variable from C declared at `∀R.R`. The result types of the two judgments are existential and may differ. [Whole-term and open-occurrence theorems](../../../../formal/Problem5/Work/Q078IdentityOriginal.lean)

## Proof

Let h be the class of the displayed λx and q the class of its supplied I. An applied lambda has a singleton operator class. Remove h from the producer predicate, keeping every edge and every call. Selection in the smaller graph implies original selection by induction on its derivation. Originally h conflicts because q was selected. Thus every remaining conflict belongs to at most one class. Positivity realizes all retained arrow equations. Any link would now be a self-link, which realization excludes. Q071 therefore supplies a split into selected classes S and low classes L for the smaller graph. This argument uses the number of heads, with no bound on sites, uses of x, argument count or term size. [Operator isolation](../../../../formal/Problem5/Work/Q075RedexSites.lean) · [Split and no-self-link proofs](../../../../formal/Problem5/Work/Q071ProducerEdges.lean)

Mark the displayed application as a single typing rule. The body keeps its labels and receives a shared declaration `x:P`, where `P = ∀X.X→X`. Labels elsewhere keep their original lambda or application rule. The identity produces q with an edge from q to the pair (a,a) because its body is its bound variable. This producer survives deletion of h. Producer functionality aligns every call at q with that same pair. If q is selected in the smaller graph, propagation to its output selects a. The split's input rule makes q high and a low. If q loses selection, it has no pending call and no package demand.

Write `Tₙ = ∀R.∀Y₁.Y₁→ … ∀Yₙ.Yₙ→R`, with distinct bound variables. Thus `T₀ = ∀R.R`. The induction types a term together with an arbitrary list of pending arguments in one shared environment. It also supplies a package Tₙ whenever the result class is both selected and low.

- A bare x uses P. A package demand on that occurrence would require q to be both selected and low.
- At the first actual call x u, u has a selected low class and hence some Tₙ. Instantiate x at Tₙ, giving x u that same Tₙ. Each later argument can consume an available package. At rank zero, instantiate bottom at an arrow to a fresh result package.
- An ordinary variable keeps its declaration. A supplied ordinary lambda uses the package of its operand when its binder is selected. An unsupplied low lambda has an unselected input and packages its body under fresh type binders. Application puts the operand on the pending list. Closed P and the package schemes survive those kind lifts.
- At the marked redex, extend the environment with x:P, type b with the remaining arguments weakened under x, and supply the literal I at P. The strict spine replay puts the pending applications outside the original redex. All other lambdas and applications, including those in C, use their ordinary rules.

The open-occurrence proof restricts the original incidence labels to the hole and reuses the same split. It initializes the free declarations with T₀, one for each lambda on the path to the hole. It makes a fresh derivation of the open redex. It does not assert that every enclosing binder has type T₀ in the whole-term derivation. [Induction and marked rule](../../../../formal/Problem5/Work/Q078IdentityTyping.lean) · [Spine replay](../../../../formal/Problem5/Work/Q062SpineReplay.lean)

## Interface for other suppliers

`PackageCaller t` requires t to be proper in every kind context, stable under a fresh type variable, and to support the following rule for every d, Γ, f, u, n. Given `Γ ⊢ f:t` and `Γ ⊢ u:Tₙ`, derive `Γ ⊢ f u:Tⱼ` for some j. The two ranks may differ. The actual supplier must type at t in every surrounding environment. For the pruned graph, `firstInputOfSelected` reduces the graph obligation to selection of the declared input whenever its retained producer q is selected. `supplierOriginal` combines these facts for the full literal term. The identity discharges them unconditionally under the three hypotheses above. Other suppliers still require their own proofs.

## Exact-type control and boundary

Take `M = λa c.(λx.c x x (x a)) I`. The binder occurs twice bare and once as a function. Q068 proves positive typing, exactly two conflicting heads, and selection of I. The control instantiates both new theorems. Put `O = ∀R.R` and `J = P→(O→P)→P→P`. The contracted term types at `P→J→P`; the original has no Fω typing at `P→J→T` for any T in any kind environment with empty term context. Thus the existential result cannot in general be strengthened to preserve a requested reduct type. No search was used. The unrestricted two-head case with arbitrary suppliers remains open. [Executable control](control.lean) · [Exact-type exclusion](../../../../formal/Problem5/Work/Q068OneWayBoundary.lean) · [Principal graph](../../../../formal/Problem5/Work/Q068OneWayGraph.lean)

For #69, the remaining question is whether every positively supplied operand at the unique live conflict admits a shared declaration. A concrete next test is to derive both `PackageCaller` and `firstInputOfSelected` uniformly for the closed unary normal form `λa.a U₁ … Uₘ`, with arbitrary normal operands in scope of a. This proof supplies the arbitrary-client half of that test.

From the repository's `formal/` directory:

```sh
lake build Problem5.Work.Q078IdentityOriginal Problem5.Work.Q068OneWayGraph
lake env leanchecker Problem5.Work.Q078IdentityTyping
lake env leanchecker Problem5.Work.Q078IdentityOriginal
lake env lean ../research/work/Q078/identity/control.lean
```
