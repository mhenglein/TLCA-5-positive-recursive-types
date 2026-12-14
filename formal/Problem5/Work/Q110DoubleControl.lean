import Problem5.Work.Q110Double
import Problem5.Work.Q025UniversalDomains

namespace Problem5.Work.Q110DoubleControl
open Omega Q055PushPeel
open Q025UniversalDomains (bottom bottomKind)

/-- Omit the middle call g (g ...), leaving one application under the z binder. -/
def once := Term.lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))

def iter : Nat → Term
  | 0 => Term.identity
  | n+1 => .app (.var 0) (iter n)

def test (n : Nat) := Term.app (.lam (iter n)) once

private abbrev K := Kind.arr .star .star
private abbrev S (a : Ty) := Ty.arr bottom a
private abbrev tx := Ty.app (.var 1) (.var 0)
private abbrev input := Ty.all .star (.arr (S tx) (.app (.var 1) (S (.var 0))))
private abbrev output := Ty.all .star (.arr (S (S tx)) (.app (.var 1) (S (S (.var 0)))))
private abbrev scheme := Ty.all K (.arr input output)

private theorem schemeTyping : HasType [] [] once scheme := by
  have kx : HasKind [.star,K] (.var 0) .star := .var rfl
  have kt : HasKind [.star,K] (.var 1) K := .var rfl
  have ktx := HasKind.app kt kx
  have ki : HasKind [K] input .star :=
    .all (.arr (.arr bottomKind ktx) (.app kt (.arr bottomKind kx)))
  have lifted : HasKind [.star,K] (input.rename Nat.succ) .star :=
    Q001Basis.kindRen ki (fun _ _ e => e)
  let ctx := [S (S tx), input.rename Nat.succ]
  have g : HasType [.star,K] ctx (.var 1) (input.rename Nat.succ) := .var rfl lifted
  have h : HasType [.star,K] (bottom::ctx) (.var 2) (input.rename Nat.succ) := .var rfl lifted
  have y : HasType [.star,K] (bottom::ctx) (.var 1) (S (S tx)) :=
    .var rfl (.arr bottomKind (.arr bottomKind ktx))
  exact .gen (.lam ki (.gen (.lam (.arr bottomKind (.arr bottomKind ktx))
    (.app (.inst g (.arr bottomKind kx)) (.lam bottomKind
      (.app (.inst h kx) (.app y (.var rfl bottomKind))))))))

private def pad : Nat → Ty → Ty
  | 0, a => a
  | n+1, a => S (pad n a)

private def ctor (n : Nat) := Ty.abs .star (pad n (.var 0))
private def E (n : Nat) := Ty.all .star (.arr (pad n (.var 0)) (pad n (.var 0)))

private theorem kpad (n : Nat) (ka : HasKind d a .star) : HasKind d (pad n a) .star := by
  induction n with
  | zero => exact ka
  | succ _ ih => exact .arr bottomKind ih

private theorem kE (n : Nat) : HasKind [] (E n) .star :=
  .all (.arr (kpad n (.var rfl)) (kpad n (.var rfl)))

private theorem ren (n : Nat) (r : Nat → Nat) :
    (ctor n).rename r = ctor n := by
  have unchanged : (pad n (.var 0)).rename (upRen r) = pad n (.var 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg S ih
  exact congrArg (Ty.abs .star) unchanged

private theorem beta (n m : Nat) :
    Conv (.app (ctor n) (pad m (.var 0))) (pad (m+n) (.var 0)) := by
  have eq : instantiate (pad n (.var 0)) (pad m (.var 0)) = pad (m+n) (.var 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg S ih
  rw [← eq]
  exact .beta

private theorem useAt (n : Nat) (h : HasType [] ctx f scheme) :
    HasType [] ctx f (.arr (E (n+1)) (E (n+2))) := by
  have kc : HasKind [] (ctor n) K := .abs (kpad n (.var rfl))
  have e0 := beta n 0
  have e1 := beta n 1
  have e2 := beta n 2
  rw [Nat.zero_add] at e0
  rw [Nat.add_comm] at e1 e2
  apply HasType.conv (h.inst kc) _ (.arr (kE _) (kE _))
  simp only [instantiate,Ty.subst,liftSub,ren]
  exact .arr (.all (.arr (.arr .refl e0) e1)) (.all (.arr (.arr .refl (.arr .refl e0)) e2))

theorem allIterates (n : Nat) : Omega.Typable (test n) := by
  have k := Q012.resultKind schemeTyping
  have body : HasType [] [scheme] (iter n) (E (n+1)) := by
    induction n with
    | zero => exact .gen (.lam (.arr bottomKind (.var rfl)) (.var rfl (.arr bottomKind (.var rfl))))
    | succ n ih => exact .app (useAt n (.var rfl k)) ih
  exact ⟨[],[],_,by simp,.app (.lam k body) schemeTyping⟩

theorem bothAt18 :
    Q001Basis.InScope 0 (test 2) ∧ Q039LinearExpansion.nodes (test 2) = 18 ∧
    Positive.Typable (test 2) ∧ Omega.Typable (test 2) := by
  have src : Positive.HasType [] (test 2) step := by
    apply Positive.HasType.app (a := .arr step step)
    · apply Positive.HasType.lam rfl
      apply Positive.HasType.app (a := step) (.var rfl rfl)
      exact .app (.var rfl rfl) (.lam rfl (.var rfl rfl))
    · apply Positive.HasType.lam rfl
      apply Positive.HasType.lam rfl
      apply Positive.HasType.app (a := R) (.var rfl rfl)
      apply Positive.HasType.fold (b := .arr (.var 1) (.var 0)) rfl
      apply Positive.HasType.lam rfl
      apply Positive.HasType.app (a := R) (.var rfl rfl)
      exact .app (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)) (.var rfl rfl)
  exact ⟨Q001Basis.scopeOfPositive src,rfl,⟨[],_,by simp,src⟩,allIterates 2⟩

end Problem5.Work.Q110DoubleControl
