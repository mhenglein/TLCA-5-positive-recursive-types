import Problem5.Work.Q110Compact

namespace Problem5.Work.Q110Identity

open Q055PushPeel (atom R step)
open Q109UnequalGaps (gapBody twoGaps)

/-- Under [f,a], the literal peel calls f on identity in its argument. -/
def clientBody : Term :=
  .app (.var 0) (.lam (.app (.var 0) (.app (.var 2) (.app (.var 1) Term.identity))))

/-- λa.(λf.f (λr.r (a (f I)))) (λg y.g (λz.g (g y))). -/
def witness : Term := .lam (.app (.lam clientBody) (.lam (.lam gapBody)))

theorem size : Q039LinearExpansion.nodes witness = 24 := rfl

theorem positive : Positive.HasType [] witness (.arr (.arr step atom) step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := .arr step step)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := atom) (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl))
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    exact .app (.var rfl rfl) (.lam rfl (.var rfl rfl))
  · exact Q110Compact.callbackPositive

theorem closed : Q001Basis.InScope 0 witness := Q001Basis.scopeOfPositive positive

theorem noOmega : ¬ Omega.Typable witness := by
  rintro ⟨d,g,t,wf,h⟩
  have good : Q015Reduction.Good d g := fun _ a loc => wf a (List.mem_of_getElem? loc)
  obtain ⟨_,_,_,_,_,_,_,_,gok,_,bodyTy,_⟩ := Q109CallbackOrigin.lambdaOrigin h good
  exact Q110Compact.redexSeedImpossible (.binder twoGaps.1) (.binder twoGaps.2)
    (.seed .start) (.arg (.binder (.arg (.arg .here)))) .here gok bodyTy

theorem separatorAt24 :
    ∃ m, Q001Basis.InScope 0 m ∧ Q039LinearExpansion.nodes m = 24 ∧
      Positive.Typable m ∧ ¬ Omega.Typable m :=
  ⟨witness,closed,size,⟨[],_,by simp,positive⟩,noOmega⟩

end Problem5.Work.Q110Identity
