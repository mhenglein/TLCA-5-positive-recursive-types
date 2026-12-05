# Partial calls of a shared normal supplier

**Proved.** Let M = C[(λx.H) W] have a closed positive typing. Suppose the designated W is selected and the principal graph of M has at most two conflicting heads. Write the literal W as

    λa₁ … aₚ b c₁ … cₛ. b U₁ … Uₘ

for any p, s and m, including zero. The Uᵢ may be arbitrary raw terms in that scope. Suppose a single closed strict System F scheme T is a Q078 package caller and the literal W has type prefixₚ(T) in every surrounding kind and term environment. Then M has a strict System F typing on the same subject. The type of M is existential. The client H and context C are unrestricted. This theorem derives the graph condition from the displayed variable occurrence. [Whole-term theorem and controls](../../../../formal/Problem5/Work/Q080DelayedHeads.lean) · [Issue #82](https://github.com/mhenglein/positive-recursive-types/issues/82)

Here prefix₀(T) = T and prefixₖ₊₁(T) = ∀A.A → prefixₖ(T) with fresh A. A package of rank n has type Tₙ = ∀R.prefixₙ(R). A package caller accepts every Tₙ at its first call and gives some Tⱼ in the same environment. The rank j may vary with the call. The scheme prefixₚ(T) accepts p arguments of arbitrary proper types, independently chosen at each use.

## Why partial uses type

1. Remove only the designated λx class from the producer predicate. Its singleton class was conflicting. Every remaining conflict maps to an old one distinct from this class. Thus at most one conflicting class survives. A positive realization excludes a self-link, so Q071 gives a split into selected and low classes. All original edges and uses remain. Retaining every producer inside W gives incidence laws for its actual syntax. [Pruned graph and contextual proof](../../../../formal/Problem5/Work/Q080DelayedOriginal.lean)
2. Each of the first p lambdas of W produces an arrow. A call at that class must use its literal domain and output by producer functionality. At b's lambda, if its class is selected, follow s produced outputs into its body. At a bare b, the body label equals the binder label. At an applied b, the head is selected by an actual call. The split's input rule therefore gives a selected low domain and a high caller. Now walk backwards. If any preceding selected lambda head were low, the split's output rule would carry lowness and selection forward to that high caller. This proves the graph route for every split, including partial applications passed elsewhere. No property of the prefix domains was needed for this graph argument. [Head route](../../../../formal/Problem5/Work/Q080DelayedHeads.lean)
3. Give x the one declaration prefixₚ(T). To consume its next prefix argument u, take any proper type A supplied by the induction for u, instantiate the next ∀ at A, and apply. The residual term has prefixₚ₋₁(T). If the arguments stop, this type is available unchanged. A bare or partial call cannot owe a package because a selected residual head is high. At the final caller, the next operand has some Tₙ. Apply the package-caller rule and consume any remaining operands using the ordinary package rule. This includes overapplication and arbitrarily many occurrences of x. Each instance has the same free-variable context. The only type variation is the explicit instantiation at each use.
4. Apply the literal λx to W at the shared scheme. The induction under binders raises prefix types along kind lifts, using stability of T. Ordinary lambda and application cases follow the Q078 pending-argument induction. Q062 spine replay places pending applications outside the marked redex. [Marked synthesis](../../../../formal/Problem5/Work/Q080DelayedTyping.lean)

## Positive controls

- For W = λa₁ … aₚ b.b, take T = ∀X.X→X. Each leading ignored binder is introduced at a fresh arbitrary A. The terminal call returns exactly the incoming package. `projectionOriginal` applies to all p. The second projection λa b.b occurs at p = 1.
- For W = λa b.b a, take T = ∀R.(∀Y.Y→R)→R. Its full shared declaration is ∀A.A→T. In the body, instantiate b at A and supply the earlier a, so the prefix argument is actually used. Q078's `packageCaller 1 1` proves the terminal rule for every incoming rank. `forwardOriginal` applies to arbitrary clients. [Supplier proofs](../../../../formal/Problem5/Work/Q080DelayedHeads.lean) · [Package-rank calculation](../../../../formal/Problem5/Work/Q078UnaryPackage.lean)
- The closed test is λa b c.(λx.c x (x a) (x a b)) (λu v.v). One collector receives the same binder bare, partially applied and saturated. Write P = o→o→o and J = P→(o→o)→o→o. Its ordinary positive derivation has type o→o→J→o. Separate proofs check selection and the principal two-head upper bound, then apply `projectionOriginal` to the literal term. The graph upper bound allows only the displayed λx and λv classes to conflict. [Executable control](../../../../formal/Problem5/Work/Q080DelayedControl.lean)

## What remains for #82

The consumer argument has no finite search or head-arity bound. For a general closed normal W, the missing supplier-side result is a strict declaration prefixₚ(T) for one package caller T at the actual head position. The graph route alone does not produce this declaration. For example, the direct construction for λa b.b (a b) would assign a a fresh rigid type A and then need to apply a to b. The derivation used for λa b.b a does not cover that call. The independent telescope theorem excludes this example under the two-head hypotheses because both a and b are called. This is a restriction on the positive graph. [Telescope handoff](https://github.com/mhenglein/positive-recursive-types/issues/82#issuecomment-7445168012)

A precise next supplier test is T = ∀R.prefix_D(R) → prefixₛ(prefix_{D−m}(R)), with D at least the greatest head arity in the normal body. Generalize each preceding aᵢ and each trailing cᵢ at its own fresh proper type. The telescope theorem implies no such non-head formal is directly applied; these formals may still be passed, repeated or captured. The normal-body induction must keep these arbitrary types when a formal occurs bare, assign bottom to local binders, and spend one prefix slot whenever b is called. Compare the resulting package calculation with Q078's unary call rule. This proposed supplier induction and its complete composition with the independent geometry result have not been kernel-checked in this branch.

## Replay

From `formal/`, run:

```sh
lake build Problem5.Work.Q080DelayedControl
lake env leanchecker Problem5.Work.Q080DelayedTyping
lake env leanchecker Problem5.Work.Q080DelayedOriginal
lake env leanchecker Problem5.Work.Q080DelayedHeads
lake env leanchecker Problem5.Work.Q080DelayedControl
```

## Integrated result

The [whole-term proof](../../../../formal/Problem5/Work/Q080NormalClients.lean) now supplies the missing declaration for every closed normal W. [C096](../../../claims/C096.md) gives the statement, rank calculation and scope.
