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

/-- The term-index injection that leaves a hole at c. -/
private def insertAt : Nat → Nat → Nat
  | 0 => Nat.succ
  | c+1 => upRen (insertAt c)

private def readIndex : Nat → Nat → Option Nat
  | 0, 0 => none
  | 0, i+1 => some i
  | _+1, 0 => some 0
  | c+1, i+1 => Nat.succ <$> readIndex c i

private theorem readInserted (c i : Nat) : readIndex c (insertAt c i) = some i := by
  induction c generalizing i with
  | zero => rfl
  | succ c ih => cases i <;> simp [insertAt,upRen,readIndex,ih]

private theorem readHole (c : Nat) : readIndex c c = none := by
  induction c with
  | zero => rfl
  | succ c ih => simp [readIndex,ih]

private theorem insertedRead (c j i : Nat) (h : readIndex c j = some i) : insertAt c i = j := by
  induction c generalizing i j with
  | zero => cases j <;> simp [readIndex] at h; simp [insertAt,h]
  | succ c ih =>
    cases j with
    | zero => simp [readIndex] at h; subst i; rfl
    | succ j =>
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg Nat.succ (ih _ _ hx)

/-- Compute the erased term. A bare occurrence of the marker has no erasure. -/
def erase? (c : Nat) : Term → Option Term
  | .var j => Term.var <$> readIndex c j
  | .lam b => Term.lam <$> erase? (c+1) b
  | .app f u => do
    let v ← erase? c u
    if f = .var c then return v
    return .app (← erase? c f) v

private theorem eraseSound (t : Term) (c : Nat) (h : erase? c t = some m) :
    Marked (insertAt c) c m t := by
  induction t generalizing c m with
  | var j =>
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    exact insertedRead _ _ _ hi ▸ Marked.var
  | lam b ih =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .lam (ih _ hu)
  | app f u hf hu =>
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp h
    by_cases eq : f = .var c
    · subst f
      simp at rest
      subst m
      exact .mark (hu _ hv)
    · simp only [if_neg eq] at rest
      obtain ⟨v',hv',heq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj heq
      exact .app (hf _ hv') (hu _ hv)

private theorem eraseComplete (marked : Marked r i m t) (eq : r = insertAt i) :
    erase? i t = some m := by
  induction marked with
  | var => subst_vars; simp [erase?,readInserted]
  | lam _ ih => simp [erase?, ih (congrArg upRen eq)]
  | @app r c f f' u u' _ _ ihf ihu =>
    have ne : f' ≠ .var c := by
      intro e
      have bad := ihf eq
      simp [e,erase?,readHole] at bad
    simp [erase?,ihu eq,ne,ihf eq]
  | mark _ ih => simp [erase?,ih eq]

theorem eraseCertificate : erase? 0 t = some m ↔ Fresh m t :=
  ⟨eraseSound t 0, fun h => eraseComplete h rfl⟩

theorem checkedRow (row : erase? 0 t = some m) :
    HasType [] [] (.app observer (.lam t)) a ↔ HasType [] [] m a :=
  (closedResults (eraseCertificate.mp row)).1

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

theorem bareIsNotMarked : ¬ Fresh m (.var 0) := by
  intro h
  have eq := eraseCertificate.mpr h
  cases eq

namespace Source
open Positive (valid)

/-- Follow finitely many head unfolds to a particular arrow. The proof uses a finite path
    and also permits noncontractive μ types. -/
private inductive Exposes : Positive.Ty → Positive.Ty → Positive.Ty → Prop where
  | arrow : Exposes (.arr a b) a b
  | mu : Exposes (Positive.unfoldBody t) a b → Exposes (.mu t) a b

private theorem lambdaBody (h : Positive.HasType g v t) (eq : v = .lam m)
    (exposes : Exposes t a b) : Positive.HasType (a :: g) m b := by
  induction h with
  | var | app => cases eq
  | lam => cases eq; cases exposes; assumption
  | fold _ _ ih => cases exposes with | mu tail => exact ih eq tail
  | unfold _ ih => exact ih eq (.mu exposes)

private theorem ren (h : Positive.HasType g m a) (r : Nat → Nat)
    (keep : ∀ i b, g[i]? = some b → g'[r i]? = some b) :
    Positive.HasType g' (renameTerm r m) a := by
  induction h generalizing g' r with
  | var loc k => exact .var (keep _ _ loc) k
  | lam k _ ih =>
    apply Positive.HasType.lam k
    apply ih
    intro i b loc
    cases i with
    | zero => exact loc
    | succ i => exact keep _ _ loc
  | app _ _ hf hu => exact .app (hf _ keep) (hu _ keep)
  | fold k _ ih => exact .fold k (ih _ keep)
  | unfold _ ih => exact .unfold (ih _ keep)

private theorem sub (h : Positive.HasType g m a) (s : Nat → Term)
    (typed : ∀ i b, g[i]? = some b → valid b = true → Positive.HasType g' (s i) b) :
    Positive.HasType g' (substTerm s m) a := by
  induction h generalizing g' s with
  | var loc k => exact typed _ _ loc k
  | lam k _ ih =>
    apply Positive.HasType.lam k
    apply ih
    intro i b loc ok
    cases i with
    | zero => exact .var loc ok
    | succ i => exact ren (typed _ _ loc ok) Nat.succ (fun _ _ e => e)
  | app _ _ hf hu => exact .app (hf _ typed) (hu _ typed)
  | fold k _ ih => exact .fold k (ih _ typed)
  | unfold _ ih => exact .unfold (ih _ typed)

/-- Same-context, same-type β subject reduction for the given positive
    head fold/unfold rules, including noncontractive positive μ bodies. -/
theorem betaPreserves (h : Positive.HasType g m a) (step : Beta m n) : Positive.HasType g n a := by
  induction h generalizing n with
  | var => cases step
  | lam k _ ih => cases step with | lam hs => exact .lam k (ih hs)
  | app f u hf hu =>
    cases step with
    | left hs => exact .app (hf hs) u
    | right hs => exact .app f (hu hs)
    | root =>
      apply sub (lambdaBody f rfl .arrow)
      intro i t loc ok
      cases i with
      | zero => exact Option.some.inj loc ▸ u
      | succ i => exact .var loc ok
  | fold k _ ih => exact .fold k (ih step)
  | unfold _ ih => exact .unfold (ih step)

theorem erasesPositive (mark : Fresh m t) (h : Positive.HasType g (.app observer (.lam t)) a) :
    Positive.HasType g m a := by
  have keep {v w : Term} (red : Steps v w) (vTyped : Positive.HasType g v a) : Positive.HasType g w a := by
    induction red with
    | refl => exact vTyped
    | next hs _ ih => exact ih (betaPreserves vTyped hs)
  exact keep (observerSteps mark) h

/-- The disjoint and nested sites in this control share the source type a. -/
theorem nestedDisjointPositive (ka : valid a = true) (kb : valid b = true) :
    Positive.HasType g (.app observer (.lam nestedDisjoint)) (.arr (.arr a (.arr a b)) (.arr a b)) := by
  let z := Positive.Ty.arr a a
  let f := Positive.Ty.arr a (.arr a b)
  have kz : valid z = true := by simp [z,valid,ka]
  have kf : valid f = true := by simp [f,valid,ka,kb]
  let ctx := a :: f :: z :: g
  have marker : Positive.HasType ctx (.var 2) z := .var rfl kz
  have x : Positive.HasType ctx (.var 0) a := .var rfl ka
  have v : Positive.HasType g (.lam nestedDisjoint) (.arr z (.arr f (.arr a b))) :=
    .lam kz (.lam kf (.lam ka (.app (.app (.var rfl kf) (.app marker (.app marker x))) (.app marker x))))
  exact .app (.lam (Q001Basis.resultValid v) (.app (.var rfl (Q001Basis.resultValid v))
    (.lam ka (.var rfl ka)))) v

end Source
end Problem5.Work.Q036MarkerRemoval
