# The shared identity preserves every field and permits independent types

The tested term is (λc.(λs.λk.k (O s) (c s) (c ((Church m) s))) (Church q)) I. Positive typing and literal-site forcing are separate theorems. The positive derivation uses the recursive stream of C108. The forcing theorem quantifies over every semantic assignment solving the full source equations, in any environment. It reads both c occurrences from their actual binder. Arrow injectivity equates their inputs, and the surrounding application identifies the bound s with the literal seed. [Formal statements](../../../../formal/Problem5/Work/Q093ForceTwo.lean) · [Outline](proof-outline.md)

On the Fω side, `Q089Numeral.forgetCount` instantiates s's shared binary constructor with a constant. Let D=∀X.X→X and J=∀X Y.D→D. That specialization gives s the endomorphism type J→J for every q. The same s retains its count-dependent declaration for O. The ordinary identity at c specializes at the seed type in one call and at J→J in the other. A continuation receives the actual observation, seed and iterated value.

The bounded checker independently solves the full source graph and checks the three designated labels. Applying the literal program to each Church projection recovers the expected normal form in all 16 combinations 0≤q,m≤3. It allows the short identity as a β representative of one.

```sh
python3 -E -B research/work/Q093/force-two/check_terms.py
python3 scripts/check_formal.py
```

This closes the proposed shared-identity construction for all counts. A context for #95 must prevent the constant-constructor specialization, or otherwise force compatible inputs in arbitrary Fω typings. That obligation remains open. [Claim C113](../../../claims/C113.md)
