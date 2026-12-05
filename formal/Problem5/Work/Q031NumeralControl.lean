import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q031NumeralControl

open Q001Basis Q013 Q016Identity Q031FixedObserver

/-- V = λz. z 2 2 K, with all applications left-associated. -/
def operand := Term.lam (.app (.app (.app (.var 0) Term.two) Term.two) Term.kestrel)
def subject := Term.app observer operand

private abbrev endo (a : Positive.Ty) := Positive.Ty.arr a a
private abbrev stream := Positive.Ty.mu (.arr (.var 1) (.var 0))
private abbrev operandType := endo (endo (endo stream))

private theorem num {g} (a : Positive.Ty) (ka : Positive.valid a = true) :
    Ordinary g Term.two (endo (endo a)) := by
  have k : Positive.valid (endo a) = true := by simp [Positive.valid, ka]
  exact .lam k (.lam ka (.app (.var rfl k) (.app (.var rfl k) (.var rfl ka))))

theorem positive : Positive.HasType [] subject (endo stream) := by
  have k {g} : Positive.HasType g Term.kestrel (endo stream) :=
    .lam rfl (.fold (b := .arr (.var 1) (.var 0)) rfl (.lam rfl (.var rfl rfl)))
  have v : Positive.HasType [] operand (.arr (endo operandType) (endo stream)) := by
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app _ k
    apply Positive.HasType.app _ (Q002.toPositive (ordinaryUnfold (num stream rfl)))
    exact .app (.var rfl rfl) (Q002.toPositive (ordinaryUnfold (num (endo stream) rfl)))
  exact .app (.lam rfl (.app (.var rfl rfl) (.lam rfl (.var rfl rfl)))) v

private abbrev p := Q027NormalTest.P
private theorem pk : Omega.HasKind d p .star := .all (.arr (.var rfl) (.var rfl))

theorem target : Omega.HasType [] [] subject Q010.fourExtra := by
  have m2 : Q012.Marked id 0 Term.two Term.two := .lam (.lam (.app .var (.app .var .var)))
  have mk : Q012.Marked id 0 Term.kestrel Term.kestrel := .lam (.lam .var)
  have body := Q012.marksType (g' := [p]) Q010.twoTwoKTyping (.app (.app (.mark m2) m2) mk) (by simp) rfl
  have v : Omega.HasType [] [] operand (.arr p Q010.fourExtra) := .lam pk body
  have ki := Q012.resultKind v
  exact .app (.lam ki (.app (.var rfl ki) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))) v

theorem operandConditions : Q027NormalTest.Normal operand ∧
    (∃ j, SimplyTyped [] operand j) ∧
    occurrences 0 (.app (.app (.app (.var 0) Term.two) Term.two) Term.kestrel) = 1 := by
  have normal : Q029NormalSpine.Normal operand := by simp [operand,Term.two,Term.kestrel,Q029NormalSpine.Normal]
  let a := Positive.Ty.var 0
  let n := endo (endo a)
  let k := Positive.Ty.arr a (endo a)
  let z := Positive.Ty.arr n (.arr n (.arr k a))
  have o : Ordinary [] operand (.arr z a) :=
    .lam rfl (.app (.app (.app (.var rfl rfl) (num a rfl)) (num a rfl)) (.lam rfl (.lam rfl (.var rfl rfl))))
  exact ⟨fun _ h => Q029NormalSpine.normalNoBeta normal h,⟨_,simplyTypedOfOrdinary o⟩,rfl⟩

theorem reducesToPublished : Steps subject Term.twoTwoK :=
  .next (observerStep operand) (.next (Beta.root (b := .app (.app (.app (.var 0) Term.two) Term.two) Term.kestrel))
    (.next (.left (.left (Beta.root (b := .var 0) (a := Term.two)))) .refl))

/-- Instantiated with System F subject reduction and the published non-typing of 22K. -/
theorem transfersExclusion {S : Term → Prop}
    (preserves : ∀ {m n}, Beta m n → S m → S n) (published : ¬S Term.twoTwoK) : ¬ S subject := by
  have keep {m n} (steps : Steps m n) (h : S m) : S n := by
    induction steps with
    | refl => exact h
    | next s _ ih => exact ih (preserves s h)
  exact fun h => published (keep reducesToPublished h)

end Problem5.Work.Q031NumeralControl
