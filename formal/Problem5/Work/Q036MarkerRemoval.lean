import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q036MarkerRemoval
open Q001Basis Q013
open Q012 (Marked)
open Q031FixedObserver (observer)
open Q027NormalTest (P)

/-- Instantiating the marker by I and undoing the index renaming removes
    exactly the inserted calls. No redex of m needs to contract. -/
theorem eraseSubstitution (mark : Marked r c m t) (s : Nat → Term)
    (old : ∀ i, s (r i) = .var i) (atMarker : s c = Term.identity) :
    Steps (substTerm s t) m := by
  induction mark generalizing s with
  | var => rw [substTerm,old]; exact .refl
  | app _ _ hf hu => exact appSteps (hf s old atMarker) (hu s old atMarker)
  | lam _ ih =>
    apply lamSteps
    apply ih
    · intro i
      cases i with
      | zero => rfl
      | succ i => simp [upRen,old,renameTerm]
    · change renameTerm Nat.succ (s _) = _
      rw [atMarker]; rfl
  | mark _ ih =>
    simp only [substTerm,atMarker]
    exact .next (Beta.root (b := .var 0)) (ih s old atMarker)

abbrev Fresh := Marked Nat.succ 0

theorem operandSteps (mark : Fresh m t) : Steps (.app (.lam t) Term.identity) m :=
  .next Beta.root (eraseSubstitution mark (fun | 0 => Term.identity | i+1 => .var i)
    (fun _ => rfl) rfl)

theorem observerSteps (mark : Fresh m t) : Steps (.app observer (.lam t)) m :=
  .next (Q031FixedObserver.observerStep _) (operandSteps mark)

open Omega

private theorem keepType (good : Q015Reduction.Good d g) (red : Steps m n)
    (typed : HasType d g m a) : HasType d g n a := by
  induction red with
  | refl => exact typed
  | next h _ ih => exact ih (Q015Reduction.subjectReduction typed good h)

private theorem pk : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem idP : HasType d g Term.identity P :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- Insert any finite marking in a derivation, including repeated or nested use. -/
theorem typeOperand (mark : Fresh m t) (hm : HasType d g m a) :
    HasType d g (.lam t) (.arr P a) :=
  .lam pk (Q012.marksType (g' := P :: g) hm mark (fun _ _ h => h) rfl)

private theorem applyObserver (v : HasType d g operand (.arr P a)) :
    HasType d g (.app observer operand) a :=
  .app (.lam (Q012.resultKind v) (.app (.var rfl (Q012.resultKind v)) idP)) v

/-- The outer observer application has exactly the erased term's result types. -/
theorem sameResult (mark : Fresh m t) (good : Q015Reduction.Good d g) :
    HasType d g (.app observer (.lam t)) a ↔ HasType d g m a :=
  ⟨keepType good (observerSteps mark), fun h => applyObserver (typeOperand mark h)⟩

/-- The marker's prescribed P domain also preserves this particular result. -/
theorem markerArrow (mark : Fresh m t) (good : Q015Reduction.Good d g) :
    HasType d g (.lam t) (.arr P a) ↔ HasType d g m a :=
  ⟨fun h => keepType good (operandSteps mark) (.app h idP), typeOperand mark⟩

theorem closedResults (mark : Fresh m t) :
    (HasType [] [] (.app observer (.lam t)) a ↔ HasType [] [] m a) ∧
    (HasType [] [] (.lam t) (.arr P a) ↔ HasType [] [] m a) :=
  ⟨sameResult mark (by simp [Q015Reduction.Good]), markerArrow mark (by simp [Q015Reduction.Good])⟩

theorem sameTypability (mark : Fresh m t) :
    Omega.Typable (.app observer (.lam t)) ↔ Omega.Typable m := by
  constructor
  · intro h; exact stepsKeep Q015Reduction.typableSubjectReduction (observerSteps mark) h
  · rintro ⟨d,g,a,wf,h⟩
    exact ⟨d,g,a,wf,applyObserver (typeOperand mark h)⟩

/-- λf x.f x x, with three calls to z across its two argument branches. -/
def twiceUsed := Term.lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))
def nestedDisjoint :=
  let call := Term.app (.var 2)
  Term.lam (.lam (.app (.app (.var 1) (call (call (.var 0)))) (call (.var 0))))

theorem nestedDisjointMarked : Fresh twiceUsed nestedDisjoint :=
  .lam (.lam (.app (.app .var (.mark (.mark .var))) (.mark .var)))

theorem nestedDisjointTarget (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasType d g (.app observer (.lam nestedDisjoint)) (.arr (.arr a (.arr a b)) (.arr a b)) :=
  applyObserver (typeOperand nestedDisjointMarked
    (.lam (.arr ka (.arr ka kb)) (.lam ka (.app (.app (.var rfl (.arr ka (.arr ka kb))) (.var rfl ka)) (.var rfl ka)))))

/-- An actual ambient variable shifts under z and x; erasure restores index 1. -/
theorem ambientControl : Fresh (.lam (.var 1)) (.lam (.app (.var 1) (.var 2))) :=
  .lam (.mark .var)

end Problem5.Work.Q036MarkerRemoval
