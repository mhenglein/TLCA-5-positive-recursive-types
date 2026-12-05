import Problem5.Work.Q075OriginTrees
import Problem5.Work.Q075Reciprocal
import Problem5.Work.Q074Direction

namespace Problem5.Work.Q075OriginControls

open Q071ProducerEdges

/-- A realized abstract graph with exactly two producer conflicts and a link
    each way. Syntax and the least literal quotient matter to the theorem. -/
inductive Label where
  | f | g | atom

inductive Arrow : Label → Label → Label → Prop where
  | f : Arrow .f .g .atom
  | g : Arrow .g .f .atom

private def mark : Label → Prop
  | .atom => False
  | _ => True

theorem abstractControl :
    FunctionalOn Arrow mark ∧ (∃ vals, Realized Arrow vals) ∧
    (∀ {i a b}, ConflictAt Arrow mark (Need Arrow mark mark) i a b → i = .f ∨ i = .g) ∧
    Link Arrow mark (Need Arrow mark mark) .f .g ∧ Link Arrow mark (Need Arrow mark mark) .g .f := by
  have det : FunctionalOn Arrow mark := by
    intro h a b c d _ e e'; cases e <;> cases e' <;> exact ⟨rfl,rfl⟩
  let body := Positive.Ty.arr (.arr (.var 0) (.var 1)) (.var 1)
  let env : Q038SourceSemantics.Env := fun _ _ => False
  let a := Q038SourceSemantics.denote (.mu body) env
  let o := env 0
  let vals : Label → Q038SourceSemantics.Value
    | .f => a
    | .g => Q038SourceSemantics.arrow a o
    | .atom => o
  have real : Realized Arrow vals := by
    intro i x y e
    cases e with
    | f => exact Q038SourceSemantics.unfoldValue (b := body) rfl env
    | g => rfl
  have f : ConflictAt Arrow mark (Need Arrow mark mark) .f .g .atom :=
    ⟨trivial,.call trivial,.f,.call trivial⟩
  have g : ConflictAt Arrow mark (Need Arrow mark mark) .g .f .atom :=
    ⟨trivial,.call trivial,.g,.call trivial⟩
  refine ⟨det,⟨vals,real⟩,?_,⟨_,_,_,_,f,g,.refl⟩,⟨_,_,_,_,g,f,.refl⟩⟩
  intro i x y bad
  cases bad.2.2.1 <;> simp

/-- The existing literal reciprocal control needs additional conflicting heads. -/
theorem controlExceedsTwo : ¬ Q073Reduction.AtMostTwo Q075Reciprocal.subject := by
  obtain ⟨_,_,_,fg,gf⟩ := Q075Reciprocal.principalCycle
  exact fun two => Q075OriginTrees.noReciprocal Q075Reciprocal.positive two fg gf

/-- The existing sharp two-head control keeps its forward link for every
    positive iteration count and is covered by the new reverse exclusion. -/
theorem iteratorOneWay (n : Nat) :
    let m := Q074Iterator.iterator (n+1)
    let x := Q074Anchors.loopHead (n+1)
    let k := Q074Anchors.kestrelHead (n+1)
    Q071Principal.Linked m x k ∧ ¬ Q071Principal.Linked m k x := by
  have forward := ((Q074Direction.uniqueLink n).2 _ _).2 ⟨rfl,rfl⟩
  exact ⟨forward,Q075OriginTrees.noReciprocal (Q074Iterator.positiveIterator _)
    (Q074Anchors.iteratorAtMostTwo _) forward⟩

end Problem5.Work.Q075OriginControls
