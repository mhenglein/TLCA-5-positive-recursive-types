import Problem5.Solution

namespace Problem5.Work.Q109OneFold

open Q055PushPeel (atom R step)
open Q013 (Beta)

/-- The stream fold is now supplied as a single shared function. -/
def shared : Term :=
  let push : Term := .lam (.app (.var 4) (.lam (.var 1)))
  let calls : Term := .app (.app (.var 0) (.lam (.app (.var 0) (.var 3))))
    (.app (.app (.var 0) push) (.var 1))
  let callback : Term := .lam (.lam (.app (.var 1)
    (.app (.var 4) (.lam (.app (.var 2) (.app (.var 2) (.var 1)))))))
  .app (.lam (.lam (.lam (.app (.lam calls) callback)))) (.lam (.app Term.identity (.var 0)))

/-- The original Q012 judgment enforces exactly one fold, at an immediate
argument of an application. All other constructor steps are unfolds. -/
theorem singleFold : Q012.OneFold [] shared (.arr atom step) := by
  apply Q012.OneFold.arg (a := Q012.castTy)
  · apply Q002.UnfoldOnly.lam rfl
    apply Q002.UnfoldOnly.lam rfl
    apply Q002.UnfoldOnly.lam rfl
    apply Q002.UnfoldOnly.app (a := .arr step step)
    · apply Q002.UnfoldOnly.lam rfl
      apply Q002.UnfoldOnly.app (a := R)
      · apply Q002.UnfoldOnly.app (a := step) (.var rfl rfl)
        exact .lam rfl (.app (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)) (.var rfl rfl))
      · apply Q002.UnfoldOnly.app (a := R) _ (.var rfl rfl)
        exact .app (.var rfl rfl) (.lam rfl (.app (.var rfl rfl) (.lam rfl (.var rfl rfl))))
    · apply Q002.UnfoldOnly.lam rfl
      apply Q002.UnfoldOnly.lam rfl
      apply Q002.UnfoldOnly.app (a := R) (.var rfl rfl)
      apply Q002.UnfoldOnly.app (a := .arr atom R) (.var rfl rfl)
      exact .lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))
  · exact .lam rfl (.site (.lam rfl (.var rfl rfl)) (.var rfl rfl))

/-- Contract the shared fold function, then its two identity redexes at
each use. The duplicating callback remains intact. -/
theorem reaches : Q001Basis.Steps shared Solution.witness := by
  refine .next Beta.root ?_
  refine .next (.lam (.lam (.left (.lam (.right (.left (.right (.lam Beta.root)))))))) ?_
  refine .next (.lam (.lam (.left (.lam (.right (.left (.right (.lam Beta.root)))))))) ?_
  refine .next (.lam (.lam (.right (.lam (.lam (.right Beta.root)))))) ?_
  exact .next (.lam (.lam (.right (.lam (.lam (.right Beta.root)))))) .refl

theorem untypable : ¬ Omega.Typable shared :=
  fun h => Solution.noOmega (Q001Basis.stepsKeep Q015Reduction.typableSubjectReduction reaches h)

theorem oneFoldCounterexample :
    ∃ m t, Q012.OneFold [] m t ∧ ¬ Omega.Typable m :=
  ⟨shared,_,singleFold,untypable⟩

end Problem5.Work.Q109OneFold
