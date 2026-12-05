# A fixed erasing probe for all target inputs

Q067, 2026-12-05. Starting at `a4fc53849601f1f13e469ec719cd12edafefdfa4`. For closed H test λb.H (λz.b). Compare its existential Fω typability to failure of Q065's universal input condition. Construct the erased body from a single open bottom variable at arbitrary kind contexts. Try to eliminate unreduced consumers that use their argument only in function position, including nonlinear redexes. Compare the source judgments separately.

## Exact forcing test

Write P=∀A.A→A, B=∀A.A and E=∀A B′.A→B′. For a raw H, Q065's `Forces H P` means that for every empty-context Fω arrow typing H:Y→Z, a single variable declared at Y can have P. The conclusion is existentially retyped at each declaration. There is no requirement that H have any arrow typing.

For any closed H, with no normalization or source premise,

    Forces H P  iff  λb.H (λz.b) is Fω-untypable.

For a literal abstraction λd.m the same condition is equivalent to *no* Fω typing ∅;d:E ⊢ m:Z at any Z. It is **nonvacuous** exactly when, in addition, ∅;d:B ⊢ m:T for at least one T. These last two equivalences work for any raw de Bruijn body; a free index outside the single declaration cannot acquire a typing. [Lean definitions and proofs](../../../formal/Problem5/Work/Q067ErasingProbe.lean) · [Q065 equivalence](../Q065/attempt.md)

**Forward probe argument.** Any typing of the probe exposes actual application premises for H and λz.b. Close their common kind context by substituting well-kinded constant constructors at every finite kind. Since H is closed, remove its term context; the erasing lambda can stay in its open context. If H forces P, Q065 gives a bottom instance at the common input Y. Q025 therefore says its normal form has no arrow beneath its leading universals. Its right-arrow count is zero. The erasing operand has a leading lambda, contradicting Q020's bound even in the open context.

**Reverse.** Any arrow input Y of H that misses P must have an arrow after the leading universals in normal form. With b:B, the same λz.b inhabits every such Y: at a normalized arrow choose its domain for z and instantiate b at its codomain. At a universal introduce its fresh kind variable, and finally convert back to Y. Thus λb.H (λz.b) has a closed typing. This fixed test uses a *bound hypothesis* b:B and requires no closed inhabitant of B.

**Single declaration.** An E-variable also supplies every such arrow-headed input. Instantiate the two endpoints, then generalize through the actual leading universals and convert. If λd.m:Y→Z with such a Y, invert at the stated arrow and retype every occurrence of d:Y through d:E, preserving Z and the literal m. In contrast, E cannot supply B by Q025. Starting with any actual input, the same variable-replacement argument always allows d:B. E can itself supply P; the contradiction for an E→Z typing uses Q065's equivalence with *bottom*. For an explicit domain missing P, the padded arrow yields □pad(E), whose variable cannot supply P. See `forcesLambdaIff`, `nonvacuousIff` and `paddedEscape`.

## Positive source and the vacuous case

Given a closed H and any positive Γ ⊢ H I : T, there exists a valid C with ∅ ⊢ λb.H (λz.b) : C→T. Invert the actual positive derivation at I. Its lambda picked one C for z. Put b:C in the outer context, reuse the same declaration at the body variable and replay every fold and unfold both on that variable and above the lambda. Restrict H to the new context using its closure, then replay all casts above the application. The source conclusion keeps T exactly; C can depend on the derivation. See `sourceProbe`.

Allowing an empty set of target arrows, **existence of a closed nonnormal H with positive H I and Forces H P is equivalent to TLCA separation**. Q065 supplies one direction. For the other take any closed positive separator M and H=K M. It already has a head redex. The literal (K M) I has a positive typing, and any target arrow for K M would provide a target typing for M as an operand. This conditional construction has no target inputs. The fixed-context gap above is the additional requirement for a nonvacuous example. See `vacuousBoundary`.

## An exclusion for arbitrary nonnormal bodies

Suppose λd.m has at least one closed target arrow and each occurrence of d is the immediate function in some application. Other variables, nested binders and redexes, including nonlinear ones, are unrestricted. Then λd.m has the **same result** at input E. In each application d N use the old argument and result types as the two instantiations of E. All other rules transport, including generalization past fresh kind variables. This rules out nonvacuous forcing for this entire syntactic class, even if H I has no known target typing. A remaining candidate must pass or return the distinguished variable as a value at least once. See `calledInput` and `calledPrecludesForcing`.

## Literal nonlinear tests

Let Tₘₙ=(m̄ n̄) K where m,n≥0 are arbitrary Church numerals. We checked two families outside the normal-operator theorem.

1. **An actual bare use.** Take H=λd z c.(λf.c d (d (f (f z)))) Tₘₙ. The same f occurs twice; the collector receives d as a value and also receives the result of calling d. The syntactic exclusion above does not apply. Still H:E→P→E→P, and H I:P→E→P has a closed target typing. In the target the two uses of f independently specialize Q010's ∀X.X→D^(nᵐ)X, where D adds an argument of type P. In the source f:R→R with R=μX.o→X, d:R→R, z:R, and c:(R→R)→R→R. Hence H I is positively typed. See `Mixed.outsideCalled`, `Mixed.atArrows`, `Mixed.acceptsIdentity`, and `Mixed.acceptsPositive`.
2. **Forces P at every input at one output.** For any closed supplier F with an Fω arrow type in Δ, put J(F)=λd.(λu.(λk.u)(λg.F(g u))) d. Then for every Y,Z in Δ the actual arrow judgments for J(F) are exactly those for I. To expand at any Y, type g:Y→A when F:A→B, type the discarded lambda at (Y→A)→B, and retain u. The reverse uses just two contractions under λd, before evaluating F. Thus at result P *every* possible input supplies P, and P is an actual input. Across all results J(F) also has E→E, with an explicit padded alternative that misses P. Positive F at any arrow type gives positive J(F) I. This applies to all Tₘₙ. It also applies to the exact Q055 mixed supplier S(W₂₂₁₁), which uses push and peel and contains the published 22K obstruction after two contractions. See `FixedOutput.arrowIff`, `fixedForces`, `noGlobalForcing`, and `twoDirectionsControl`. [Q010 supplier](../Q010/indexed-iteration.md) · [Q055 supplier and published premise](../Q055/attempt.md)

The graph replay checks each H, H I, and the closed probe for (m,n)=(0,0),(1,1),(2,2) in both families. All 18 are source-positive or simple; the recursive graphs pass the fold-only filter. The three additional graphs with the Q055 supplier are positive recursive and remain unresolved by the graph filters (21, 22 and 24 classes, respectively). Their target witnesses come from the proofs above. These are finite checks of the literal graphs. Run `PYTHONDONTWRITEBYTECODE=1 python3.11 research/work/Q067/graphs.py`. [Replay](graphs.py)

## Verdict and next obligation

No nonvacuous forcing witness with positive H I has been established. A concrete complete test for a lambda candidate now needs three facts: positive (λd.m) I, a target typing of m under d:B, and exclusion of **every** result under d:E. Fixing the result at P, observing a bare use of d or discovering one mixed source cycle is insufficient. For a new candidate, look for a bare occurrence passed to an independently constrained nonlinear consumer. Prove the failure under E without imposing that consumer's result type. Independent review is pending.

The new module is self-contained apart from its two repository imports. Build and replay from `formal/` using `lake build +Problem5.Work.Q067ErasingProbe` and `lake env leanchecker Problem5.Work.Q067ErasingProbe`.
