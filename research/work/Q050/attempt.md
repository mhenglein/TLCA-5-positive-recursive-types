# A closed consumer that would settle separation

At every closed arrow H:Y→Z, consider a fresh variable with declaration Y. A cyclic domain gives this one variable arrow instances A₀→A₁,…,Aₙ₋₁→A₀ with n positive. Substituting a closed K:Y for the variable supplies the same cycle for K, which C056 excludes. The closed application interface reaches every possible typing in every kind context. Hence a positive H that accepts K at the stream endomorphism and forces a cycle at every target input would yield a separator. This is a sufficient route.

The control is an entire family. For H equal to the application of any two Church numerals, Q010's explicit higher-kinded typing of H K supplies a possible input Y of H. K has type Y, which rules out any variable cycle at Y. The theorem `numeralDomainsEscape` exposes that counterexample input existentially, using the checked common-domain interface. This includes 22K. A successful operator must force the property across all its arrow typings. [Lean criterion](../../../formal/Problem5/Work/Q050CycleConsumer.lean) · [Open issue #52](https://github.com/mhenglein/positive-recursive-types/issues/52)

## A shared observer tried at every iteration count

For Hₙ=λp x h j.j (h x) (h (p x)) (h (pⁿ x)), the actual source equations force the same endomorphism value at K in every assignment. An explicit System F derivation of the identical subject avoids that cycle even when p and h are reused. The same target h accepts different input types by ordinary proper-type polymorphism. The result strengthens the two-numeral control and shows why enforcing an equation only on the source side is insufficient. [C058](../../claims/C058.md) · [Candidate derivations and ordinary simple-type exclusion](shared-observer/attempt.md) · [Actual raw sites and target declarations](../../../formal/Problem5/Work/Q050SharedObserver.lean)

## Closing both functions and keeping all three values

Take I=λa.a and T=λa b c w.w a b c. Use the literal head Fₙ=λp x.Hₙ p x I T. Both supplied functions are closed. I returns each observed value. T passes all three values, in their original order, to one continuation.

For every n and every assignment at Fₙ K, the label of the literal K is X→X and X=Z→X for its own two binder labels. Project the source equations down to the application of Hₙ to the outer p. Its variable lookup gives that very p the forced endomorphism. The outer application and the two binders of K give the claimed raw-site equality. There is a positive derivation with the same R=μX.o→X as before. The infinite output equation excludes every ordinary simple typing.

In System F let B=∀X.X, T₀=B and Tᵢ₊₁=B→Tᵢ. Give K the declaration Y=∀A.A→B→A. The identity specializes at T₀, T₁ and Tₙ. The continuation accepts exactly these three field types and returns B. This yields a closed typing for Fₙ K, with the seed x still bound by the head. K:Y then rules out a cycle at this input of Fₙ. All n are covered, including 0 and 1.

From `formal/`, run `lake build Problem5.Work.Q050ClosedObserver` and `lake env leanchecker Problem5.Work.Q050ClosedObserver`. Use `atLiteralK`, `notSimplyTyped`, `target` and `noForcedCycle` to replay the separate conclusions. The next candidate must rule out every escaping target declaration. Simply preserving every output allows heterogeneous fields. [Checked derivations](../../../formal/Problem5/Work/Q050ClosedObserver.lean) · [Issue #52](https://github.com/mhenglein/positive-recursive-types/issues/52)
