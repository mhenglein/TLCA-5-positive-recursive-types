import Problem5.Target

namespace Problem5.Controls

private def atom := Positive.Ty.var 0
/-- F = (F → X) → X, with X free. -/
private def fTy := Positive.Ty.mu (.arr (.arr (.var 0) (.var 1)) (.var 1))
private def gTy := Positive.Ty.arr fTy atom
private def hTy := Positive.Ty.arr atom (.arr atom atom)

/-- Both applications in λf g h. h (f g) (g f) use the positive cycle. -/
theorem mutualPositive :
    Positive.HasType [] Term.mutualApps (.arr fTy (.arr gTy (.arr hTy atom))) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  have f : Positive.HasType [hTy, gTy, fTy] (.var 2) fTy := .var rfl rfl
  have g : Positive.HasType [hTy, gTy, fTy] (.var 1) gTy := .var rfl rfl
  have h : Positive.HasType [hTy, gTy, fTy] (.var 0) hTy := .var rfl rfl
  have fg : Positive.HasType _ (.app (.var 2) (.var 1)) atom := .app (.unfold f) g
  exact .app (.app h fg) (.app g f)

private def poly := Omega.Ty.all .star (.arr (.var 0) (.var 0))
private theorem polyKind : Omega.HasKind [] poly .star := .all (.arr (.var rfl) (.var rfl))
private def combiner := Omega.Ty.arr poly (.arr poly poly)

/-- Instantiate each polymorphic argument at its own closed type. -/
theorem mutualOmega :
    Omega.HasType [] [] Term.mutualApps (.arr poly (.arr poly (.arr combiner poly))) := by
  apply Omega.HasType.lam polyKind
  apply Omega.HasType.lam polyKind
  apply Omega.HasType.lam (.arr polyKind (.arr polyKind polyKind))
  have f : Omega.HasType [] [combiner, poly, poly] (.var 2) poly := .var rfl polyKind
  have g : Omega.HasType [] [combiner, poly, poly] (.var 1) poly := .var rfl polyKind
  have h : Omega.HasType [] [combiner, poly, poly] (.var 0) combiner :=
    .var rfl (.arr polyKind (.arr polyKind polyKind))
  have ff : Omega.HasType _ _ (.var 2) (.arr poly poly) := .inst f polyKind
  have gg : Omega.HasType _ _ (.var 1) (.arr poly poly) := .inst g polyKind
  exact .app (.app h (.app ff g)) (.app gg f)

/-- The Fω typing of λx. x x already uses only System F rules. -/
theorem selfAppOmega : Omega.HasType [] [] Term.selfApp (.arr poly poly) := by
  apply Omega.HasType.lam polyKind
  have x : Omega.HasType [] [poly] (.var 0) poly := .var rfl polyKind
  have f : Omega.HasType [] [poly] (.var 0) (.arr poly poly) := .inst x polyKind
  exact .app f x

private def endo (t : Positive.Ty) := Positive.Ty.arr t t

private theorem numeralTwo (a : Positive.Ty) (ok : Positive.valid a = true) :
    Positive.HasType [] Term.two (endo (endo a)) := by
  have oka : Positive.valid (endo a) = true := by simp [endo, Positive.valid, ok]
  apply Positive.HasType.lam oka
  apply Positive.HasType.lam ok
  have f : Positive.HasType [a, endo a] (.var 1) (endo a) := .var rfl oka
  exact .app f (.app f (.var rfl ok))

/-- Urzyczyn's control with α = μp. X → p and K : α → α. -/
theorem twoTwoKPositive :
    Positive.HasType [] Term.twoTwoK (endo (.mu (.arr (.var 1) (.var 0)))) := by
  let body := Positive.Ty.arr (.var 1) (.var 0)
  let a := Positive.Ty.mu body
  have k : Positive.HasType [] Term.kestrel (endo a) := by
    apply Positive.HasType.lam rfl
    apply Positive.HasType.fold (b := body) rfl
    exact .lam rfl (.var rfl rfl)
  exact .app (.app (numeralTwo (endo a) rfl) (numeralTwo a rfl)) k

end Problem5.Controls
