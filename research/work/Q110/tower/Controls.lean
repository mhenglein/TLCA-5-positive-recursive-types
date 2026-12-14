import Problem5.Work.Q110TowerFlat

namespace Problem5.Work.Q110Tower.Controls
open Q001Basis Q110UnarySurface Q110UnaryNecessary

/-- Both g and y are applied, the seed is also captured, and the body calls
the prefix binder on the result of the inner call. -/
example (n : Nat) : Omega.Typable (closeTerm 1 (.app (.lam (chain 0 n))
    (.lam (.lam (.app (.var 0) (.app (.var 2) (.app (.var 1) (.lam (.var 0))))))))) :=
  safeIteration (.lam (.call rfl (.call rfl (.supply rfl (.leaf (tag := .rigid) rfl)))))
    (by decide) n

example : Inputs 0 (.lam (.app (.var 1) (.lam (.app (.var 0) (.var 1))))) ∧
    Calls [.callback,.ordinary] (.lam (.app (.var 1) (.lam (.app (.var 0) (.var 1))))) := by
  simp [Inputs,Calls]

example : ¬ Calls [.callback,.ordinary]
    (.lam (.app (.var 1) (.lam (.lam (.app (.var 0) (.var 1)))))) := by
  simp [Calls]

example : ¬ Inputs 0 (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) := by
  simp [Inputs]

example : Inputs 0 (.lam (.app (.var 0) (.app (.var 1) (.var 0)))) := by
  simp [Inputs]

end Problem5.Work.Q110Tower.Controls

namespace Problem5.Work.Q110TowerFlat.Controls

example : Special true 1 (.app (.var 1) (.app (.var 1) (.var 0))) ∧
    ¬ Special false 1 (.app (.var 1) (.app (.var 1) (.var 0))) := by
  simp [Special,Needs]

example : Special false 1 (.lam (.app (.var 2) (.lam (.var 0)))) ∧
    ¬ Special true 1 (.lam (.app (.var 1) (.lam (.var 0)))) := by
  simp [Special,Needs]

example : ¬ Special true 1 (.app (.var 1) (.app (.var 0) (.app (.var 1) (.var 0)))) := by
  simp [Special,Needs]

example : ¬ Active 0 (.lam (.app (.var 0) (.var 1))) ∧
    Active 0 (.lam (.app (.var 1) (.var 0))) := by
  simp [Active]

end Problem5.Work.Q110TowerFlat.Controls
