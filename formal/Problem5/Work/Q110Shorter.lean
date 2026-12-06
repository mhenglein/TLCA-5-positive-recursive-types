import Problem5.Work.Q109Separation

namespace Problem5.Work.Q110Shorter

open Omega
open Q055PushPeel (atom R step)
open Q038SourceSemantics

/-! A one-node-shorter callback removes the unused seed binder. -/

def callback : Term :=
  .lam (.app (.var 0)
    (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))

def body : Term :=
  .app (.var 0)
    (.lam (.app (.var 0)
      (.app (.var 2) (.app (.var 1) Term.kestrel))))

def witness : Term := .lam (.app (.lam body) callback)

theorem callbackNotPositive : ¬ Positive.HasType g callback t := by
  intro h
  have eqs := Q038SourceSemantics.sourceEquations h (fun _ _ => False)
  change Equations (List.map (fun t => denote t (fun _ _ => False)) g)
      (.lam (.app (.var 0)
        (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))) (denote t (fun _ _ => False)) at eqs
  simp only [Equations, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at eqs
  obtain ⟨a, b, root, c, fn, arg, z, e, lamEq, inner, d, fn2, arg2,
    f, fn3, arg3, zEq⟩ := eqs
  grind only [→ arrowInj, → noInputLoop]

theorem size : Q039LinearExpansion.nodes witness = 24 := rfl

private theorem appCallbackAt (h : Positive.HasType g m t)
    (eq : m = .app (.lam body) callback) :
    ∃ a b, Positive.HasType g (.lam body) (.arr a b) ∧
      Positive.HasType g callback a := by
  induction h with
  | var | lam => cases eq
  | app hf hu _ _ => cases eq; exact ⟨_, _, hf, hu⟩
  | fold _ _ ih => exact ih eq
  | unfold _ ih => exact ih eq

private theorem callbackAt (h : Positive.HasType g m t) (eq : m = witness) :
    ∃ a b, Positive.HasType (a :: g) callback b := by
  induction h with
  | var | app => cases eq
  | lam _ hb _ =>
    cases eq
    obtain ⟨a, b, _, hc⟩ := appCallbackAt hb rfl
    exact ⟨_, _, hc⟩
  | fold _ _ ih => exact ih eq
  | unfold _ ih => exact ih eq

theorem noPositive : ¬ Positive.Typable witness := by
  rintro ⟨g, a, good, h⟩
  obtain ⟨_, _, callbackTyping⟩ := callbackAt h rfl
  exact callbackNotPositive callbackTyping

/-! A shorter callback has the two syntactic gaps, but changes the result
    interface from `step` to `R`.  Check its positive side before attempting
    to transport the unrestricted obstruction. -/

def shortGapBody : Term :=
  .app (.var 1) (.lam (.app (.var 2) (.var 1)))

def shortCallback : Term := .lam (.lam shortGapBody)

def shortClientBody : Term :=
  .app (.var 0) (.lam (.app (.var 0)
    (.app (.var 2) (.app (.var 1) Term.identity))))

def shortWitness : Term := .lam (.app (.lam shortClientBody) shortCallback)

theorem shortGap :
    Q109GapSpines.Gap 1 1 shortGapBody :=
  .use (.binder .call)

theorem shortNoZeroGap :
    ¬ Q109GapSpines.Gap 1 0 shortGapBody := by
  intro h
  cases h with
  | use out => cases out
  | fn inner => cases inner
  | arg inner =>
    cases inner with
    | binder inner =>
      cases inner with
      | use out => cases out
      | fn inner => cases inner
      | arg inner => cases inner

theorem shortCallbackPositive :
    Positive.HasType ctx shortCallback (.arr step step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := R) (.var rfl rfl)
  apply Positive.HasType.fold (b := .arr (.var 1) (.var 0)) rfl
  apply Positive.HasType.lam rfl
  exact Positive.HasType.app (.var rfl rfl) (.var rfl rfl)

theorem shortPositive :
    Positive.HasType [] shortWitness (.arr (.arr step atom) step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := .arr step step)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := atom)
      (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl))
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    exact .app (.var rfl rfl) (.lam rfl (.var rfl rfl))
  · exact shortCallbackPositive

theorem shortSize : Q039LinearExpansion.nodes shortWitness = 22 := rfl

theorem shortPositiveTypable : Positive.Typable shortWitness :=
  ⟨[], _, by simp, shortPositive⟩

theorem shortClosed : Q001Basis.InScope 0 shortWitness :=
  Q001Basis.scopeOfPositive shortPositive

end Problem5.Work.Q110Shorter
