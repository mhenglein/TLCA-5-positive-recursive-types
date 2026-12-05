# A strict System F caller for a closed unary normal supplier

Q068 / Q078, issues #69 and #80. Base `782ef8a86bc1512537198e22a6dec09a145ad609`.

**Question.** Can the same declaration for λx.b accept every finite package when b is normal, has no leading lambda, and has no free variable besides x?

**Route.** Choose one fresh result variable R. Give x enough polymorphic input slots for every variable head in b. Prove by induction that a neutral subterm spends its head arity in slots and an abstraction receives a proper type. Then specialize R afresh at each call to accommodate the actual operand's rank.

## Exact judgment

Write prefix₀(T) = T and prefixₖ₊₁(T) = ∀A.A → prefixₖ(T), with A fresh for T. Let Pₙ = ∀R.prefixₙ(R). For b as above, set D = maxSpine(b) and m = headArity(b). D counts the largest variable-head arity anywhere in b, including inside arguments. The fixed scheme is

    S = ∀R. prefix_D(R) → prefix_(D−m)(R).

For every kind context d and term context g, `supplierAt` gives `SystemF d g (.lam b) S`. It also permits any larger D. `unaryPackage` returns S with this typing and the exact `Q078IdentityTyping.PackageCaller S` interface. Neither proof requires source positivity or a graph.

## Derivation

Give the outer x the declaration prefix_D(R). Under each inner lambda introduce its variable at P₀ = ∀A.A. It too can specialize to prefix_D(R). For any normal subterm, the induction supplies a proper type and a strict System F derivation. At a variable-headed application its function has at least one slot by the global bound D. Instantiate that slot at the argument's own proper type and apply. The result has one fewer slot, with the same tail R. The result type of a lambda argument can be its actual arrow type. Applying this induction to the non-lambda body yields exactly prefix_(D−m)(R). Abstract x and generalize R.

Given f:S and u:Pₙ, lift the two derivations under fresh A. Specialize f's R to prefix_(n−D)(A). Specialize u's result parameter to prefix_(D−n)(A). The function input and operand type both become prefix_max(n,D)(A), since nested prefix lengths add. Apply and generalize A. The literal f u receives P_((D−m)+(n−D)). Here subtraction is truncated at zero. The proof uses the five strict System F rules and syntactic type equalities. The rule works for any raw f and u with those typings, so each occurrence of one declared f may use a different n.

## Controls and validation

For λx.x (λy.y x x x), the outer head takes one argument and the inner head takes three. The scheme has D=3, m=1. A call at input P₀ returns P₂ and a call at P₅ returns P₄. The zero-arity case λx.x gives D=m=0 and preserves each input rank. P₀ may be an assumed operand type in an open client. No closed inhabitant of P₀ is needed.

[Lean module](../../../../formal/Problem5/Work/Q078UnaryPackage.lean). From `formal/` run `lake build +Problem5.Work.Q078UnaryPackage` and `lake env leanchecker Problem5.Work.Q078UnaryPackage`. The issue handoff records the axiom readback and instantiated control checks.

The following checks can be piped to `lake env lean --stdin` from `formal/`.

```lean
import Problem5.Work.Q078UnaryPackage
open Problem5 Problem5.Omega Problem5.Work
open Q043ConsumerSets Q048OpenTails Q078UnaryPackage

private def body : Term :=
  .app (.var 0) (.lam (.app (.app (.app (.var 0) (.var 1)) (.var 1)) (.var 1)))

private theorem bodyTyped : SystemF d g (.lam body) (scheme 3 1) := by
  apply supplierAt (b := body)
  · simp [body, Q029NormalSpine.Normal]
  · simp [body, Q001Basis.InScope]
  · intro u e; cases e
  · decide

example (h : SystemF d g u (packageTy 0)) :
    SystemF d g (.app (.lam body) u) (packageTy 2) := callAt bodyTyped h

example (h : SystemF d g u (packageTy 5)) :
    SystemF d g (.app (.lam body) u) (packageTy 4) := callAt bodyTyped h

example (h : SystemF d g u (packageTy n)) :
    SystemF d g (.app (.lam (.var 0)) u) (packageTy n) := by
  have idTy : SystemF d g (.lam (.var 0)) (scheme 0 0) :=
    supplierAt (b := .var 0) trivial (by simp [Q001Basis.InScope]) (fun _ e => by cases e) (by decide)
  simpa using callAt idTy h
```

## Scope and next question

The theorem covers exactly one leading lambda and a variable-headed normal body. An open supplier with captured declarations or a supplier with additional leading lambdas needs a separate proof. The remaining integration step for this family is to discharge the graph-side first-input condition and apply the selected-supplier theorem to the whole unreduced client.

The graph premise and the whole-term application are now proved by the coordinator. [C094](../../../claims/C094.md)
