import Problem5.Work.Q110UnaryNecessary
import Problem5.Work.Q110UnarySharp
open Problem5 Problem5.Work Q110UnaryNecessary
#print axioms necessary
example : Unary Q110Identity.clientBody := by trivial
example : Unary (.lam Q109UnequalGaps.gapBody) := by trivial
example : Inputs 0 Q110Identity.clientBody := by
  simp [Inputs, Q110Identity.clientBody, Term.identity]
example : Calls [.callback, .ordinary] Q110Identity.clientBody := by
  exact .inr (.inl rfl)
example : ¬ Calls [.callback] (.app (.var 0) (.lam (.lam (.app (.var 0) (.var 1))))) := by
  simp [Calls]
example : Calls [.callback] (.app (.var 0) (.lam (.lam (.app (.var 1) (.var 0))))) := by
  exact .inr (.inl rfl)
example : ¬ Inputs 0 (.app (.var 0) (.app (.var 0) (.var 1))) := by
  simp [Inputs]
