import Problem5.Work.Q073Reduction

namespace Problem5.Work.Q101ThreeHeadModel

open Q071ProducerEdges
open Q038SourceSemantics (Value arrow)

inductive Label where
  | left | middle | step | tail | atom
  deriving DecidableEq

inductive E : Label → Label → Label → Prop where
  | left : E .left .middle .middle
  | middle : E .middle .step .step
  | step : E .step .tail .tail
  | tail : E .tail .atom .tail

abbrev P (x : Label) := x ≠ .atom

inductive Call : Label → Prop where
  | left : Call .left
  | middle : Call .middle
  | step : Call .step

abbrev Selected := Need E P Call
abbrev Conflict := ConflictAt E P Selected

theorem deterministic : FunctionalOn E P := by
  intro h a b c d _ first second
  cases first <;> cases second <;> exact ⟨rfl,rfl⟩

private def level : Nat → Value
  | 0 => fun _ => True
  | n+1 => arrow (level n) (level n)

def value : Label → Value
  | .atom => fun _ => False
  | .tail => level 0
  | .step => level 1
  | .middle => level 2
  | .left => level 3

theorem realized : Realized E value := by
  intro h a b edge
  cases edge <;> first | rfl | funext p; simp [value,level,arrow]

theorem annotation : Annotations E P Call [] Term.twoTwoK .step := by
  have leftNum : Annotations E P Call [] Term.two .left :=
    .lam (by decide) .left (.lam (by decide) .middle
      (.app .middle .middle (.var rfl) (.app .middle .middle (.var rfl) (.var rfl))))
  have rightNum : Annotations E P Call [] Term.two .middle :=
    .lam (by decide) .middle (.lam (by decide) .step
      (.app .step .step (.var rfl) (.app .step .step (.var rfl) (.var rfl))))
  have constant : Annotations E P Call [] Term.kestrel .step :=
    .lam (by decide) .step (.lam (by decide) .tail (.var rfl))
  exact .app .middle .middle (.app .left .left leftNum rightNum) constant

private theorem unselectedAtom {v : Label} (h : Selected v) : v ≠ .atom := by
  induction h with
  | call u => cases u <;> decide
  | result _ _ edge _ => cases edge <;> decide

/-- Exactly these three labels conflict in this particular annotation. -/
theorem conflicts (h : Label) : (∃ a b, Conflict h a b) ↔ h = .left ∨ h = .middle ∨ h = .step := by
  constructor
  · rintro ⟨a,b,_,_,edge,sel⟩
    cases edge <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact (unselectedAtom sel rfl).elim
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,_,by decide,.call .left,.left,.call .middle⟩
    · exact ⟨_,_,by decide,.call .middle,.middle,.call .step⟩
    · exact ⟨_,_,by decide,.call .step,.step,.result (.call .step) (by decide) .step⟩

/-- All three conflict heads are necessary for any semantically realized
    annotation of the published subject. The labels refer to that annotation. -/
theorem necessary (det : FunctionalOn e p) (sem : Realized e vals)
    (ann : Annotations e p u g Term.twoTwoK v) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Link e p (Need e p u) a b ∧
      Link e p (Need e p u) b c ∧ Link e p (Need e p u) a c := by
  obtain ⟨a,b,c,ab,bc,ac⟩ := Q073Triangle.twoTwoKTriangle det ann
  have ne {x y} (link : Link e p (Need e p u) x y) : x ≠ y := by
    rintro rfl
    exact noSelfLink (edge := e) (vals := vals) (prod := p) (sel := Need e p u) sem link
  exact ⟨a,b,c,ne ab,ne bc,ne ac,ab,bc,ac⟩

end Problem5.Work.Q101ThreeHeadModel
