import Problem5.Work.Q110UnarySurface
import Problem5.Work.Q110Identity

namespace Problem5.Work.Q110UnarySharp
open Q001Basis Q110UnarySurface Q110Identity

/-- Permit the first input r in f (λr.r u) to act once as an operator.
    The callback and the remaining payload u must still satisfy Safe. -/
theorem oneException :
    ∃ b u, Safe [.ordinary, .ordinary] b ∧ Safe [.rigid, .callback, .ordinary] u ∧
      closeTerm 1 (.app (.lam (.app (.var 0) (.lam (.app (.var 0) u)))) (.lam b)) = witness ∧
      InScope 0 witness ∧ Positive.Typable witness ∧ ¬ Omega.Typable witness := by
  refine ⟨.lam Q109UnequalGaps.gapBody, .app (.var 2) (.app (.var 1) Term.identity),
    ?_, ?_, rfl, closed, ⟨[],_,by simp,positive⟩, noOmega⟩
  · exact .lam (.call rfl (.lam (.call rfl (.call rfl (.leaf (tag := .ordinary) rfl)))))
  · exact .call rfl (.supply rfl (.leaf (tag := .rigid) rfl))

end Problem5.Work.Q110UnarySharp
