# Every size-17 residual accepts the fixed observer

Translation chat, 5 December 2026. Q035 / #37. Implementation base `b7e516332310acf2285bc9217239b3f17e54516d`. Input list at `a4df351bcc45c38dfb878754db4ca0006b3dc912`.

## Exact result

Let I=λx.x, P=∀X:*.X→X and L=λk.k I. For each of the **35 distinct literal operands V** at S17-01 through S17-35, there is a closed proper type A with ∅;∅ ⊢ V:P→A. Consequently ∅;∅ ⊢ L V:A for that same A. All derivations use Curry System F rules. The repository's Fω judgments therefore hold too.

The input list is the `remaining` field of the coordinator's size-17 row in Git blob `4e8d2e732634f36fa9ad15cf97e9798257d6e0d4`. Its order supplies the stable IDs. The real V and both outer lambdas of L and I occur in the typing. [Pinned inputs](https://github.com/mhenglein/positive-recursive-types/blob/a4df351bcc45c38dfb878754db4ca0006b3dc912/research/work/Q034/results/sites-through-17.jsonl) · [`allSize17AtP`, `allSize17`, `residualCount`](../../../../formal/Problem5/Work/Q035LetReplay.lean)

## Construction

1. For V=λz.body, remove direct applications z s in the body while retaining a mark on s. Decrease each de Bruijn index above the removed binder. Track z under each lambda. Each of the 35 unmarked subjects now has one application (λx.b) v that can contract. Keep this application intact.
2. Infer monotypes for ordinary abstractions and use arrow unification with an occurs check for application. At (λx.b) v infer v first. Quantify precisely those variables in its inferred type that are free of the term environment. Type b with x at this scheme. Each occurrence of x specializes the scheme with its own fresh variables. The emitted argument proof generalizes v, and the function proof binds x at the resulting universal type. Ordinary application checks their agreement.
3. A small Lean checker evaluates the evidence. A successful result contains a proof of the exact typing of its erased term. It checks the variable lookup, type-variable scope, arrow domains, universal introduction under the weakened context, and instantiation by capture-free type substitution. Only variables, arrows and kind-* universals are accepted as annotations. Residual monotype variables share one fresh ambient proper variable after unification.
4. From the marks, Lean constructs a proof of `Q012.Marked Nat.succ 0` and applies `Q012.marksType`. Equality with the published V is checked on the restored operand. After abstracting z:P, generalize the single remaining type variable and specialize it at the closed P. This keeps the closed input P and yields a closed result. In the literal L, its binder k: P→A consumes I:P. No beta contraction or subject expansion is needed. [Marker theorem](../../../../formal/Problem5/Work/Q012.lean) · [Inference and evidence emitter](replay.py)

## Measured coverage

| Supplied v | Scheme used for the redex parameter | Closed literal typings |
| --- | --- | ---: |
| λu v.u | ∀A B.A→B→A | 11/11 |
| λu.u | ∀A.A→A | 19/19 |
| λu.u a for an outer variable a:T | ∀R.(T→R)→R | 3/3 |
| λu.u I | ∀T R.((T→T)→R)→R | 2/2 |

The three captured-variable cases are S17-05, S17-06 and S17-16. The two applied-identity cases are S17-15 and S17-26. In total, 22 arguments generalize one proper variable and 13 generalize two. All 35 have one restored marker and one let-generalized argument. No case needed a bottom-typed binder or a handwritten choice of scheme.

For S17-05 the unmarked term is λa b.(λx.x (x (λe.b))) (λu.u a). Under a:T and b:T→R, the supplier takes scheme ∀S.(T→S)→S. Give λe.b type T→(T→R). The inner x specializes at T→R and returns T→R. The outer x specializes at R and returns R. The type T of captured a stays fixed at both occurrences. The same check on S17-01 gives the familiar let-bound K with separate instances for x b and x (x b).

## Verification and use

From the repository root run:

```sh
python3.11 research/work/Q035/let-replay/replay.py --check
(cd formal && lake build Problem5.Work.Q035LetReplay)
(cd formal && lake env leanchecker Problem5.Work.Q035LetReplay)
```

The Python check reads the pinned Git object and compares the complete regenerated table with the checked-in one. Use `--input <file.jsonl>` if the file is available separately. With a new file in the same format, `--emit` prints the table for a new Lean replay and reports inference failures as UNKNOWN. The committed theorem covers the pinned list only. The checker also rejects a removed mark when the restored term differs, an out-of-scope type variable, and application of a universal value without instantiation. On the unmarked test λy.(λx.x x) y the inference rejects generalizing the captured monotype of y.

Lean 4.33.1 built and kernel-replayed the new module. Axiom readback for `allSize17AtP` and `allSize17` lists only `propext` and `Quot.sound`. The base repository checks passed 36 infrastructure tests and replayed 435 registered declarations.

**Handoff to #35/#36/#37.** The 35 earlier target unknowns all have positive target certificates. This result takes the input list as given. The completeness of the size census and the source-positive certificates are separate contributions. No size enumeration was run here. TLCA Problem 5 remains open. For a new residual list the next test is whether the same context-aware generalization verifies all its exposed redexes.
