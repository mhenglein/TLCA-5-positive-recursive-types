import Problem5.Work.Q110Minimum

namespace Problem5.Work.Q120Pair
open Omega Q015Reduction Q039LinearExpansion
open Q110Minimum (observer callback core witness)

/-- Unlike the existing witness, here x is bound outside a. -/
def inner := Term.lam (.app (.var 1) (.app (.var 1) (.var 0)))
def second := Term.app (.lam inner) callback

theorem positive : Positive.HasType [] second (.arr observer observer) := by
  apply Positive.HasType.app (a := .arr observer observer)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := observer) (.var rfl rfl)
    exact .app (.var rfl rfl) (.var rfl rfl)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := Q055PushPeel.R) (.var rfl rfl)
    apply Positive.HasType.app (a := Q055PushPeel.atom)
    · exact .unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)
    apply Positive.HasType.app (a := Q055PushPeel.R) (.var rfl rfl)
    exact .fold (b := .arr (.var 1) (.var 0)) rfl (.lam rfl (.var rfl rfl))

private def swap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => i+2

/-- Retain the whole declaration of x through generalization. At the
lambda rule exchange the two declarations and weaken the closed argument. -/
private theorem move (ht : HasType d g m t) (shape : m = inner)
    (ctx : g = D :: Γ) (cb : HasType d Γ callback D) : HasType d Γ witness t := by
  induction ht generalizing D Γ with
  | var | app => cases shape
  | @lam _ A _ _ _ ka body _ =>
    cases shape
    cases ctx
    have client := weakenRen body swap (w := D :: A :: Γ) (by
      intro i
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl)
    have arg := weakenRen cb Nat.succ (w := A :: Γ) (fun _ => rfl)
    exact .lam ka (.app (.lam (Q012.resultKind cb) client) arg)
  | gen _ ih =>
    cases ctx
    exact .gen (ih shape rfl (typeLiftFull cb _))
  | inst _ ka ih => exact .inst (ih shape ctx cb) ka
  | conv _ eq ka ih => exact .conv (ih shape ctx cb) eq ka

theorem noOmega : ¬ Omega.Typable second := by
  rintro ⟨d,Γ,t,wf,ht⟩
  obtain ⟨_,_,_,_,ok,fn,cb⟩ := Q109CallbackOrigin.appInputs ht
    (fun _ a loc => wf a (List.mem_of_getElem? loc))
    (show second = .app (.lam inner) callback from rfl)
  have w := move (Q027NormalTest.lambdaBody fn ok) rfl rfl cb
  exact Q110Minimum.noOmega ⟨_,_,_,by
    intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
    exact ok i a hi, w⟩

def IsAnswer (m : Term) :=
  Q001Basis.InScope 0 m ∧ nodes m = 18 ∧ Positive.Typable m ∧ ¬ Omega.Typable m

theorem pair : IsAnswer witness ∧ IsAnswer second ∧ witness ≠ second :=
  ⟨⟨Q110Minimum.closed, Q110Minimum.size, ⟨[],_,by simp,Q110Minimum.positive⟩,
    Q110Minimum.noOmega⟩,
   ⟨Q001Basis.scopeOfPositive positive,rfl,⟨[],_,by simp,positive⟩,noOmega⟩, by decide⟩

end Problem5.Work.Q120Pair
