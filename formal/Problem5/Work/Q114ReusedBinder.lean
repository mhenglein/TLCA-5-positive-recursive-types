import Problem5.Work.Q110Identity

namespace Problem5.Work.Q114ReusedBinder

open Q038SourceSemantics (Value Equations arrow arrowInj noInputLoop sourceEquations)

/-- A literal call from one specified binder to the other, at any depth. -/
inductive BinderCall : Nat → Nat → Term → Prop where
  | here : BinderCall i j (.app (.var i) (.var j))
  | under : BinderCall (i+1) (j+1) b → BinderCall i j (.lam b)
  | fn : BinderCall i j f → BinderCall i j (.app f u)
  | arg : BinderCall i j u → BinderCall i j (.app f u)

private theorem callArrow (atCall : BinderCall i j m) (eqs : Equations ctx m v)
    (fn : ctx[i]? = some a) (arg : ctx[j]? = some b) : ∃ t, a = arrow b t := by
  induction atCall generalizing ctx v with
  | here =>
    obtain ⟨p, call, input⟩ := eqs
    have ap := Option.some.inj (fn.symm.trans call)
    have bp := Option.some.inj (arg.symm.trans input)
    exact ⟨_, bp ▸ ap⟩
  | under _ ih =>
    obtain ⟨_, _, _, body⟩ := eqs
    exact ih body fn arg
  | fn _ ih =>
    obtain ⟨_, left, _⟩ := eqs
    exact ih left fn arg
  | arg _ ih =>
    obtain ⟨_, _, right⟩ := eqs
    exact ih right fn arg

/-- Somewhere f receives a lambda that calls the same f on its own parameter. -/
inductive ReusesBinder : Term → Prop where
  | root : BinderCall (i+1) 0 b → ReusesBinder (.app (.var i) (.lam b))
  | under : ReusesBinder b → ReusesBinder (.lam b)
  | fn : ReusesBinder f → ReusesBinder (.app f u)
  | arg : ReusesBinder u → ReusesBinder (.app f u)

private theorem inconsistent (uses : ReusesBinder m) (eqs : Equations ctx m v) : False := by
  induction uses generalizing ctx v with
  | root inner =>
    obtain ⟨p, fn, x, y, arrowArg, body⟩ := eqs
    have outer := callArrow inner body (by exact fn) rfl
    obtain ⟨_, both⟩ := outer
    have same := (arrowInj both).1
    exact noInputLoop (same ▸ arrowArg)
  | under _ ih =>
    obtain ⟨_, _, _, body⟩ := eqs
    exact ih body
  | fn _ ih =>
    obtain ⟨_, left, _⟩ := eqs
    exact ih left
  | arg _ ih =>
    obtain ⟨_, _, right⟩ := eqs
    exact ih right

/-- The obstruction holds under arbitrary enclosing syntax, contexts and result types. -/
theorem noPositive (uses : ReusesBinder m) : ¬ Positive.Typable m := by
  rintro ⟨_, _, _, typed⟩
  exact inconsistent uses (sourceEquations typed (fun _ _ => False))

/-- Replace the inner identity in the 24-node example with the peel's parameter. -/
def candidate : Term := .lam (.app
  (.lam (.app (.var 0) (.lam (.app (.var 0) (.app (.var 2) (.app (.var 1) (.var 0)))))))
  (.lam (.lam Q109UnequalGaps.gapBody)))

theorem candidateExcluded :
    Q001Basis.InScope 0 candidate ∧ Q039LinearExpansion.nodes candidate = 23 ∧
      ¬ Positive.Typable candidate := by
  refine ⟨by simp [candidate, Q001Basis.InScope, Q109UnequalGaps.gapBody], rfl, noPositive ?_⟩
  exact .under (.fn (.under (.root (.arg (.arg .here)))))

end Problem5.Work.Q114ReusedBinder
