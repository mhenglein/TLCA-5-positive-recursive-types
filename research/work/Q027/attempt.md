# Encoding typability in a normal fixed-type test

Master thread, Q027, base `7a5891a`. Completed for the repository target.

Let I = λx.x and P = ∀X.X→X. Write E(x)=x, E(λx.b)=l (λx.E(b)), and E(f u)=(a E(f)) E(u). Use fresh markers and shift their de Bruijn indices under binders. Set H(M)=λl a.E((λu.I) M). The one-marker test uses one binder for both l and a.

1. **Exact typing.** In any context assigning P to each designated marker, E(m) has type t exactly when m has t. The reverse proof erases a direct call at either marker. An arrow typing for that variable forces its endpoints to be β-convertible. Both directions commute with constructor generalization, instantiation and conversion. Even coincident markers work.
2. **Close the judgment.** Invert each prescribed outer arrow, allowing conversion of the binder type in its context. A typing of the encoded discarder forces a typing of its argument M. Conversely a typing of a closed M can be restricted to the empty term context and generalized over its kind context. This gives both tests the prescribed types. The construction is structural on the finite input syntax.
3. **Normality and simple typing.** Every application introduced by E has a variable at the head of its spine. Lean checks the absence of any step of full term β-reduction. For an ordinary simple derivation assign l:(C→C)→C and a:C→C→C, where C is one free type atom. Every encoded original term has type C. Thus all closed two-marker tests inhabit the same closed-term judgment in the ordinary calculus.
4. **Controls.** The fixed target judgment succeeds on H(I). It fails on H(W W), using the independent unbounded-prefix proof in [Q028](../Q028/attempt.md). Both test heads are closed, β-normal, and have the same ordinary simple type. This rules out deciding the prescribed judgment from those facts alone. A Problem 5 witness also needs positive typing of M; the failure control supplies no such witness.

[Lean module](../../../formal/Problem5/Work/Q027NormalTest.lean), especially `encodingIff`, `oneIff`, `twoIff`, `testsNormal`, `testsClosed`, `twoOrdinary`, `normalTestSeparation`, and `oppositeControls`. Run `cd formal && lake build Problem5.Work.Q027NormalTest`.

[Urzyczyn, *Type reconstruction in Fω*](https://doi.org/10.1017/S0960129597002302) studies existential Curry Fω reconstruction. [Wells, *Typability and type checking in System F are equivalent and undecidable*](https://doi.org/10.1016/S0168-0072%2898%2900047-5) studies the second-order system. These citations provide context. The proofs above use only repository judgments. The remaining separation question is whether such a fixed test fails on an input with a positive recursive derivation.
