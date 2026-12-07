import Problem5.Work.Q110Compact

namespace Problem5.Work.Q112Shorter

open Omega
open Q055PushPeel (atom R step)
open Q109UnequalGaps (gapBody twoGaps)

/-! A 21-node candidate captures the outer result variable and adds two
    binders around the captured value.  It is outside the literal census. -/

def capturedGapBody : Term :=
  .app (.var 1) (.lam (.app (.var 2)
    (.lam (.lam (.var 5)))))

def capturedCallback : Term := .lam (.lam capturedGapBody)

def capturedClientBody : Term :=
  .app (.var 0) (.lam (.app (.var 0)
    (.app (.var 1) (.lam (.var 3)))))

def capturedWitness : Term :=
  .lam (.app (.lam capturedClientBody) capturedCallback)

abbrev capturedK : Positive.Ty := .arr (.arr step R) R

theorem capturedSize : Q039LinearExpansion.nodes capturedWitness = 22 := rfl

theorem capturedCallbackPositive :
    Positive.HasType [R] capturedCallback capturedK := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.fold (b := .arr (.var 1) (.var 0)) rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := step) (.var rfl rfl)
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := step) (.var rfl rfl)
  apply Positive.HasType.lam rfl
  apply Positive.HasType.fold (b := .arr (.var 1) (.var 0)) rfl
  apply Positive.HasType.lam rfl
  exact .var rfl rfl

theorem capturedPositive :
    Positive.HasType [] capturedWitness (.arr R R) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := capturedK)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := .arr step R) (.var rfl rfl)
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := R) (.var rfl rfl)
    apply Positive.HasType.app (a := .arr step R) (.var rfl rfl)
    apply Positive.HasType.lam rfl
    exact .var rfl rfl
  · exact capturedCallbackPositive

theorem capturedClosed : Q001Basis.InScope 0 capturedWitness :=
  Q001Basis.scopeOfPositive capturedPositive

/-! The captured candidate is not a separator.  In the unrestricted system the
    outer declaration can be given the bottom type `∀X.X`.  The callback's
    shared declaration then uses the closed continuation family
    `∀X.(Q → A) → A`, where `Q = O → A` and `A = O → O`.  This lets the
    captured value inhabit each required result independently. -/

abbrev omegaO : Omega.Ty := .all .star (.var 0)
abbrev omegaA : Omega.Ty := .arr omegaO omegaO
abbrev omegaY : Omega.Ty := omegaO
abbrev omegaQ : Omega.Ty := .arr omegaY omegaA
abbrev omegaG : Omega.Ty := .all .star (.arr (.arr omegaQ omegaA) omegaA)
abbrev omegaK : Omega.Ty := .arr omegaG (.arr omegaY omegaA)

theorem omegaOKind : Omega.HasKind [] omegaO .star := by
  apply Omega.HasKind.all
  exact .var rfl

theorem omegaAKind : Omega.HasKind [] omegaA .star := by
  exact .arr omegaOKind omegaOKind

theorem omegaYKind : Omega.HasKind [] omegaY .star := omegaOKind

theorem omegaQKind : Omega.HasKind [] omegaQ .star := by
  exact .arr omegaYKind omegaAKind

theorem omegaGKind : Omega.HasKind [] omegaG .star := by
  apply Omega.HasKind.all
  have qk : Omega.HasKind [.star] omegaQ .star := by
    simpa [omegaQ, omegaA, omegaY, omegaO, Omega.Ty.rename, upRen] using
      (Q001Basis.kindRen omegaQKind (d' := [.star])
        (r := Nat.succ) (fun _ _ h => h))
  have ak : Omega.HasKind [.star] omegaA .star := by
    simpa [omegaA, omegaO, Omega.Ty.rename, upRen] using
      (Q001Basis.kindRen omegaAKind (d' := [.star])
        (r := Nat.succ) (fun _ _ h => h))
  exact .arr (.arr qk ak) ak

theorem omegaKKind : Omega.HasKind [] omegaK .star := by
  exact .arr omegaGKind (.arr omegaYKind omegaAKind)

private theorem omegaAStarKind : Omega.HasKind [.star] omegaA .star := by
  simpa [omegaA, omegaO, Omega.Ty.rename, upRen] using
    (Q001Basis.kindRen omegaAKind (d' := [.star])
      (r := Nat.succ) (fun _ _ h => h))

private theorem omegaQStarKind : Omega.HasKind [.star] omegaQ .star := by
  simpa [omegaQ, omegaA, omegaY, omegaO, Omega.Ty.rename, upRen] using
    (Q001Basis.kindRen omegaQKind (d' := [.star])
      (r := Nat.succ) (fun _ _ h => h))

private theorem omegaKStarKind : Omega.HasKind [.star] omegaK .star := by
  simpa [omegaK, omegaG, omegaQ, omegaA, omegaY, omegaO,
    Omega.Ty.rename, upRen] using
    (Q001Basis.kindRen omegaKKind (d' := [.star])
      (r := Nat.succ) (fun _ _ h => h))

private theorem omegaWeak {t : Omega.Ty} (h : Omega.HasKind [] t .star)
    (closed : t.rename (fun i => i) = t) (d : List Omega.Kind) :
    Omega.HasKind d t .star := by
  rw [← closed]
  exact Q001Basis.kindRen h (d' := d) (r := fun i => i)
    (fun _ _ h => by simp at h)

private theorem omegaCapturedUse (t : Omega.Ty) (kt : Omega.HasKind [] t .star) :
    Omega.HasType [] [omegaO] (.var 0) t := by
  have h : Omega.HasType [] [omegaO] (.var 0) omegaO :=
    .var (by simp) omegaOKind
  exact .inst h kt

theorem capturedCallbackOmega :
    Omega.HasType [] [omegaO] capturedCallback omegaK := by
  apply Omega.HasType.lam omegaGKind
  apply Omega.HasType.lam omegaYKind
  have outerG : Omega.HasType [] [omegaY, omegaG, omegaO]
      (.var 1) (.arr (.arr omegaQ omegaA) omegaA) := by
    have h : Omega.HasType [] [omegaY, omegaG, omegaO]
        (.var 1) omegaG := .var (by simp) omegaGKind
    simpa [omegaG, omegaQ, omegaA, omegaY, omegaO, Omega.instantiate,
      Omega.Ty.subst, Omega.liftSub, upRen] using
      h.inst omegaOKind
  apply Omega.HasType.app (a := .arr omegaQ omegaA) outerG
  apply Omega.HasType.lam omegaQKind
  have innerG : Omega.HasType [] [omegaQ, omegaY, omegaG, omegaO]
      (.var 2) (.arr (.arr omegaQ omegaA) omegaA) := by
    have h : Omega.HasType [] [omegaQ, omegaY, omegaG, omegaO]
        (.var 2) omegaG := .var (by simp) omegaGKind
    simpa [omegaG, omegaQ, omegaA, omegaY, omegaO, Omega.instantiate,
      Omega.Ty.subst, Omega.liftSub, upRen] using
      h.inst omegaOKind
  apply Omega.HasType.app (a := .arr omegaQ omegaA) innerG
  apply Omega.HasType.lam omegaQKind
  apply Omega.HasType.lam omegaOKind
  exact .var (by simp) omegaOKind

theorem capturedClientOmega :
    Omega.HasType [] [omegaK, omegaO] capturedClientBody omegaQ := by
  have fAt : Omega.HasType [] [omegaK, omegaO] (.var 0) omegaK :=
    .var (by simp) omegaKKind
  apply Omega.HasType.app (a := omegaG) fAt
  apply Omega.HasType.gen
  have qk := omegaWeak omegaQKind rfl [.star]
  have ak := omegaWeak omegaAKind rfl [.star]
  apply Omega.HasType.lam (.arr qk ak)
  apply Omega.HasType.app (a := omegaQ)
  · exact .var (by simp) (.arr qk ak)
  · apply Omega.HasType.app (a := omegaG)
    · simpa [omegaK, omegaG, omegaQ, omegaA, omegaY, omegaO,
        Omega.Ty.rename, upRen] using
        (.var (by simp) (omegaWeak omegaKKind rfl [.star]) :
          Omega.HasType [.star]
            ((.arr omegaQ omegaA) ::
              List.map (Omega.Ty.rename Nat.succ) [omegaK, omegaO])
            (.var 1) (omegaK.rename Nat.succ))
    · apply Omega.HasType.gen
      have qk' := omegaWeak omegaQKind rfl [.star, .star]
      have ak' := omegaWeak omegaAKind rfl [.star, .star]
      apply Omega.HasType.lam (.arr qk' ak')
      have h : Omega.HasType [.star, .star]
          [.arr omegaQ omegaA, .arr omegaQ omegaA, omegaK, omegaO]
          (.var 3) omegaO := .var (by simp)
            (omegaWeak omegaOKind rfl [.star, .star])
      exact h.inst (omegaWeak omegaAKind rfl [.star, .star])

theorem capturedOmega : Omega.Typable capturedWitness := by
  refine ⟨[], [], .arr omegaO omegaQ, by simp, ?_⟩
  apply Omega.HasType.lam omegaOKind
  apply Omega.HasType.app (a := omegaK)
  · apply Omega.HasType.lam omegaKKind
    exact capturedClientOmega
  · exact capturedCallbackOmega

end Problem5.Work.Q112Shorter
