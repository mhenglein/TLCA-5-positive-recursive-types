import Problem5.Work.Q110Shorter

namespace Problem5.Work.Q110OneGapTarget

open Omega Q110Shorter

private def idInput (a : Ty) : Ty :=
  let sx := Ty.arr (a.rename Nat.succ) (.var 0)
  .all .star (.arr sx sx)

private def idOutput (a : Ty) : Ty :=
  let ao := a.rename Nat.succ
  .all .star (.arr (.arr ao (.var 0)) (.arr ao (.arr ao (.var 0))))

private def peel (a : Ty) : Ty :=
  let ao := a.rename Nat.succ
  .all .star (.arr (.arr ao ao) ao)

private theorem shiftKind (h : HasKind d a k) : HasKind (j :: d) (a.rename Nat.succ) k :=
  Q001Basis.kindRen h (fun _ _ found => found)

private theorem idInputKind (k : HasKind d a .star) : HasKind d (idInput a) .star :=
  .all (.arr (.arr (shiftKind k) (.var rfl)) (.arr (shiftKind k) (.var rfl)))

private theorem idOutputKind (k : HasKind d a .star) : HasKind d (idOutput a) .star :=
  .all (.arr (.arr (shiftKind k) (.var rfl)) (.arr (shiftKind k) (.arr (shiftKind k) (.var rfl))))

private theorem peelKind (k : HasKind d a .star) : HasKind d (peel a) .star :=
  .all (.arr (.arr (shiftKind k) (shiftKind k)) (shiftKind k))

private theorem actualId (k : HasKind d a .star) : HasType d g Term.identity (idInput a) :=
  .gen (.lam (.arr (shiftKind k) (.var rfl)) (.var rfl (.arr (shiftKind k) (.var rfl))))

/-- The call inside the peel specializes the constructor T at the identity on types. -/
private theorem idUse (h : HasType [.star, .star] g f (omegaF.rename Nat.succ)) :
    HasType [.star, .star] g f (.arr (idInput (.var 1)) (idOutput (.var 1))) := by
  have kt : HasKind [.star, .star] (.abs .star (.var 0)) omegaK := .abs (.var rfl)
  apply HasType.conv (.inst h kt)
  · exact .arr (.all (.arr (.arr .refl .beta) .beta)) (.all (.arr (.arr .refl .beta) .beta))
  · exact .arr (idInputKind (.var rfl)) (idOutputKind (.var rfl))

/-- The outer call specializes the same constructor T at the constant type O. -/
private theorem peelUse (h : HasType [.star] g f omegaF) :
    HasType [.star] g f (.arr (peel omegaO) (peel omegaO)) := by
  have kt : HasKind [.star] (.abs .star (.var 1)) omegaK := .abs (.var rfl)
  apply HasType.conv (.inst h kt)
  · exact .arr (.all (.arr (.arr .refl .beta) .beta)) (.all (.arr (.arr .refl .beta) .beta))
  · exact .arr (peelKind (.var rfl)) (peelKind (.var rfl))

private abbrev observer := Ty.arr (idOutput omegaO) omegaO
private theorem observerKind : HasKind [.star] observer .star :=
  .arr (idOutputKind (.var rfl)) (.var rfl)

private theorem fromCallback (callback : HasType [.star] [observer] shortCallback omegaF) :
    Omega.Typable shortWitness := by
  have kf := Q012.resultKind callback
  refine ⟨[.star], [], .arr observer (peel omegaO), by simp, .lam observerKind (.app (.lam kf ?_) callback)⟩
  apply HasType.app (peelUse (.var rfl kf))
  apply HasType.gen
  have ko : HasKind [.star, .star] (.var 1) .star := .var rfl
  apply HasType.lam (.arr ko ko)
  apply HasType.app (.var rfl (.arr ko ko))
  apply HasType.app (a := idOutput (.var 1))
  · exact .var rfl (.arr (idOutputKind ko) ko)
  · exact .app (idUse (.var rfl (shiftKind kf))) (actualId ko)

theorem shortWitnessOmega : Omega.Typable shortWitness :=
  fromCallback shortCallbackOmega

theorem bothAt22 :
    Q001Basis.InScope 0 shortWitness ∧ Q039LinearExpansion.nodes shortWitness = 22 ∧
      Positive.Typable shortWitness ∧ Omega.Typable shortWitness :=
  ⟨shortClosed, shortSize, shortPositiveTypable, shortWitnessOmega⟩

end Problem5.Work.Q110OneGapTarget
