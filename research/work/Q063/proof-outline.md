# One input for the normal client and the literal numeral pair

5 December 2026. Q063, based on `8c607b5450f8080c05523b4d1e3b9f8d5f573dad`. Ordinary proof with Lean declarations.

## Input and conclusion

Given a simple D, a derivation of ⊢₊ H : (R→R)→a with R = μX.D→X, a proof that H is β-normal, and m,n ≥ 0, produce typings of H ((num(m) num(n)) K) on the identical pure term. The positive result is a. The target result is existential. All term and kind contexts in the final target judgments are empty.

## Construction

1. **Type the operand in the source.** At any one-stream type A, num(n) has type (A→A)→(A→A) by n applications of its step variable in a single context. In the left numeral take A=R→R, in the right take A=R. Under x:R, the abstraction λz.x takes D→R, so a fold gives it R. Abstracting x gives K:R→R. Two applications type the literal Uₘₙ at R→R. Use the assumed H typing and the source application rule. See `sourceSupplier`, `sourcePositive` and `normalApplication`.

2. **Keep one declaration for H's parameter.** Put T₀=B and Tⱼ₊₁=E(D)→Tⱼ. Q057's stream fact gives, for every lower bound b, some j≥b with a derivation at Tⱼ in the current context. The generalized marker rule accepts a proper declaration Y when every term with type Y in that context can also take Tⱼ→Tₖ for some k≥j at each j. When the marker is applied to an operand with Tⱼ, use this instance with that operand. Its output k still meets b. Type shifts under quantification, neutral simple heads, stream abstraction, consuming an argument, and transport through fold and unfold follow Q057. All uses of the bound variable keep the same Y. This proves `Q057SimpleStream.normalClientAt`.

3. **Choose Y.** Ordinary System F instantiation of Sᵣ(D) at Tⱼ gives Tⱼ→Tⱼ₊ᵣ. The equality follows by induction on r. The substituted copy of E(D) is closed. Thus `schemeAction` meets the marker premise even when r=0. For every r, `operator` gives H:Sᵣ(D)→T for some proper T.

4. **Type the literal supplier at that same input.** For f:*→*, let Lᵢ(f)=∀X.X→fⁱ(X). Set r=nᵐ. Q010's `numeralAtConstructors` and `numeralStep` give the literal application num(m) num(n) the type ∀f:*→*.L₁(f)→Lᵣ(f). Specialize f to λX.E(D)→X. Constructor β-conversion sends each Lᵢ(f) to Sᵢ(D), by induction on i. The term K has S₁(D) by two abstractions and one generalization. One application gives Uₘₙ:Sᵣ(D). This is `supplierAt`. Embed the System F derivation from step 3 into Fω and apply it at r=nᵐ. No reduction or expansion of the pure term is used.

## Checks and scope

`Control.identityTwoTwo` preserves the exact four-input result. `Control.observesTwoTwo` applies a stream returned by the parameter. `Control.higherTwoTwo` uses the same literal operand at Q057's non-atomic stream domain. The proofs are by induction and cover all finite offsets and all simple D. No kind bound or finite search enters the argument.

From `formal/`, run `lake build Problem5.Work.Q063IteratedSupplier` and `lake env leanchecker Problem5.Work.Q063IteratedSupplier`. The parent Q057 module can be replayed with the same commands. There is no inferred System F derivation for the combined term. Extending the common-input argument to general one-stream suppliers remains open.
