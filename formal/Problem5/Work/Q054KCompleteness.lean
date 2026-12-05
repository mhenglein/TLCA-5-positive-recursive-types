import Problem5.Work.Q049KCycle
import Problem5.Work.Q038SourceSemantics
import Problem5.Work.Q031FixedObserver

namespace Problem5.Work.Q054KCompleteness

open Q001Basis Q013 Q016Identity
open Q031FixedObserver (client occurrences SimplyTyped)
open Q027NormalTest (Normal P)

abbrev operator (n : Nat) (h : Term) := client (n+1) h

private theorem feedExtra (n : Nat) (h : Term) :
    feed (n+1) h = feed n (.app h Term.identity) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (Term.app · Term.identity) ih

private theorem fixedSub (m : Term) (scope : InScope n m) (agree : ∀ i, i < n → s i = .var i) :
    substTerm s m = m := by
  induction m generalizing n s with
  | var => exact agree _ scope
  | app _ _ f u => simp [substTerm,f scope.1 agree,u scope.2 agree]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih scope
    intro i lt
    cases i with
    | zero => rfl
    | succ j => simp [agree j (Nat.lt_of_succ_lt_succ lt),renameTerm]

private theorem substFeed (n : Nat) (s : Nat → Term) (m : Term) :
    substTerm s (feed n m) = feed n (substTerm s m) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Term.app · Term.identity) ih

private theorem feedStep (n : Nat) (st : Beta f u) : Beta (feed n f) (feed n u) := by
  induction n with
  | zero => exact st
  | succ n ih => exact .left ih

/-- Three literal contractions: supply K, select h, discard the first I. -/
theorem recovers (sc : InScope 0 h) : Steps (.app (operator n h) Term.kestrel) (feed n h) := by
  have root := Beta.root (b := feed (n+1) (.app (.var 0) h)) (a := Term.kestrel)
  rw [substFeed,substTerm,substTerm,fixedSub h sc (by omega)] at root
  change Beta (.app (operator n h) Term.kestrel) (feed (n+1) (.app Term.kestrel h)) at root
  rw [feedExtra n (.app Term.kestrel h)] at root
  have constHead : Beta (.app Term.kestrel h) (.lam h) := by
    have st := Beta.root (b := .lam (.var 1)) (a := h)
    change Beta (.app Term.kestrel h) (.lam (renameTerm Nat.succ h)) at st
    have closedRen (m : Term) {k : Nat} (hs : InScope k m) (r : Nat → Nat) (keep : ∀ i, i < k → r i = i) :
        renameTerm r m = m := by
      induction m generalizing k r with
      | var => simp [renameTerm,keep _ hs]
      | app _ _ f u => simp [renameTerm,f hs.1 r keep,u hs.2 r keep]
      | lam b ih =>
        apply congrArg Term.lam
        apply ih hs
        intro i lt
        cases i with
        | zero => rfl
        | succ j => simp [upRen,keep j (Nat.lt_of_succ_lt_succ lt)]
    rwa [closedRen h sc Nat.succ (by omega)] at st
  have discard := Beta.root (b := h) (a := Term.identity)
  rw [fixedSub h sc (by omega)] at discard
  exact .next root (.next (feedStep n (.left constHead)) (.next (feedStep n discard) .refl))

open Omega

/-- A single closed K-compatible input, ∀A:*. A → P → A. -/
def selector := Ty.all .star (.arr (.var 0) (.arr P (.var 0)))

private theorem pk : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem sk : HasKind d selector .star := .all (.arr (.var rfl) (.arr pk (.var rfl)))

theorem kSelector : HasType d g Term.kestrel selector :=
  .gen (.lam (.var rfl) (.lam pk (.var rfl (.var rfl))))

private theorem putHead (hh : HasType d g h a) (entry : g[0]? = some selector) :
    HasType d g (.app (.app (.var 0) h) Term.identity) a := by
  have v : HasType d g (.var 0) selector := .var entry sk
  have f : HasType d g (.var 0) (.arr a (.arr P a)) := .inst v (Q012.resultKind hh)
  exact .app (.app f hh) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))

private theorem replay (ht : HasType d g m t) (eq : m = feed n h) (entry : g[0]? = some selector) :
    HasType d g (feed n (.app (.app (.var 0) h) Term.identity)) t := by
  induction ht generalizing n h with
  | gen _ ih =>
    apply HasType.gen
    apply ih eq
    simp [List.getElem?_map,entry]
    rfl
  | inst _ k ih => exact .inst (ih eq entry) k
  | conv _ e k ih => exact .conv (ih eq entry) e k
  | var loc k =>
    cases n with
    | zero => cases eq; exact putHead (.var loc k) entry
    | succ => cases eq
  | lam k hb _ =>
    cases n with
    | zero => cases eq; exact putHead (.lam k hb) entry
    | succ => cases eq
  | app hf hu f _ =>
    cases n with
    | zero => cases eq; exact putHead (.app hf hu) entry
    | succ n => cases eq; exact .app (f rfl entry) hu

private theorem feedScope (sc : InScope 0 h) (n : Nat) : InScope 0 (feed n h) := by
  induction n with
  | zero => exact sc
  | succ n ih => exact ⟨ih, by change 0 < 1; decide⟩

/-- Exact result at every fixed kind context and well-kinded term environment. -/
theorem fixedInput (sc : InScope 0 h) (ok : Q015Reduction.Good d g) :
    HasType d g (operator n h) (.arr selector t) ↔ HasType d g (feed n h) t := by
  constructor
  · intro op
    have keep {m v : Term} (path : Steps m v) (ht : HasType d g m t) : HasType d g v t := by
      induction path with
      | refl => exact ht
      | next st _ ih => exact ih (Q015Reduction.subjectReduction ht ok st)
    exact keep (recovers sc) (.app op kSelector)
  · intro body
    apply HasType.lam sk
    rw [feedExtra]
    exact replay (restrictTerm (g' := selector :: g) body (feedScope sc n) (by omega)) rfl rfl

theorem targetIff (sc : InScope 0 h) :
    Omega.Typable (.app (operator n h) Term.kestrel) ↔
      ∃ t, HasType [] [] (operator n h) (.arr selector t) := by
  constructor
  · intro hK
    obtain ⟨t,feedTy⟩ := Q019FixedType.closedTarget (feedScope sc n)
      (stepsKeep Q015Reduction.typableSubjectReduction (recovers sc) hK)
    exact ⟨t,(fixedInput sc (by intro i a e; simp at e)).mpr feedTy⟩
  · rintro ⟨t,ht⟩
    exact ⟨[],[],t,by simp,.app ht kSelector⟩

private abbrev idSrc := Positive.Ty.arr (.var 0) (.var 0)
def sourceSelector (s : Positive.Ty) := Positive.Ty.arr s (.arr idSrc s)

private theorem ordinaryAppend (ht : Ordinary g m s) (extra : List Positive.Ty) :
    Ordinary (g ++ extra) m s := by
  induction ht with
  | var atI ok =>
    exact .var (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).choose]) ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ f u => exact .app f u

private theorem applySlots (lib : List Slot) (ht : Positive.HasType g m (telescope lib a)) :
    Positive.HasType g (feed lib.length m) a := by
  induction lib generalizing a with
  | nil => exact ht
  | cons o os ih => exact .app (ih ht) (identityAtSlot o)

theorem sourceApplication (head : Ordinary [] h (telescope lib a)) :
    let s := telescope lib a
    Positive.HasType [] (operator lib.length h) (.arr (sourceSelector s) a) ∧
    Positive.HasType [] Term.kestrel (sourceSelector s) ∧
    Positive.HasType [] (.app (operator lib.length h) Term.kestrel) a := by
  intro s
  have ks : Positive.valid s = true := resultValid (Q002.toPositive (ordinaryUnfold head))
  have ksel : Positive.valid (sourceSelector s) = true := by simp [sourceSelector,Positive.valid,idSrc,ks]
  have op : Positive.HasType [] (operator lib.length h) (.arr (sourceSelector s) a) := by
    apply Positive.HasType.lam ksel
    rw [feedExtra]
    apply applySlots lib
    exact .app (.app (.var rfl ksel) (Q002.toPositive (ordinaryUnfold (ordinaryAppend head [_]))))
      (.lam rfl (.var rfl rfl))
  have k : Positive.HasType [] Term.kestrel (sourceSelector s) := .lam ks (.lam rfl (.var rfl ks))
  exact ⟨op,k,.app op k⟩

private theorem normalNest (n : Nat) (hn : Q029NormalSpine.Normal b) : Normal (nest n b) := by
  induction n with
  | zero => exact fun _ st => Q029NormalSpine.normalNoBeta hn st
  | succ _ ih => exact Q027NormalTest.normalLam ih

/-- The same literal H is normal, ordinarily simply typed, uses k once, and
    with K as argument has a positive typing and no unrestricted target typing. -/
theorem complete : Target.Separation ↔
    ∃ (lib : List Slot) (a : Positive.Ty) (h : Term) (j : Q014Translation.SimpleTy),
      let n := lib.length
      let s := telescope lib a
      InScope 0 h ∧ Ordinary [] h s ∧ Normal (operator n h) ∧
      SimplyTyped [] (operator n h) j ∧ occurrences 0 (feed (n+1) (.app (.var 0) h)) = 1 ∧
      Positive.HasType [] (operator n h) (.arr (sourceSelector s) a) ∧
      Positive.HasType [] (.app (operator n h) Term.kestrel) a ∧
      ¬ Omega.Typable (.app (operator n h) Term.kestrel) := by
  constructor
  · intro sep
    obtain ⟨lib,a,b,hn,hh,_,bad⟩ := (Q029NormalSpine.normalLibraryBoundary
      (@Q015Reduction.typableSubjectReduction)).mp sep
    have sc := scopeOfPositive (Q002.toPositive (ordinaryUnfold hh))
    have pos := sourceApplication hh
    exact ⟨lib,a,nest lib.length b,_,sc,hh,Q031FixedObserver.clientNormal (normalNest _ hn),
      Q031FixedObserver.simplyTypedOfOrdinary (Q031FixedObserver.clientOrdinary hh _),
      Q031FixedObserver.usedOnce sc,pos.1,pos.2.2,
      fun hK => bad (stepsKeep Q015Reduction.typableSubjectReduction (recovers sc) hK)⟩
  · rintro ⟨lib,a,h,_,_,_,_,_,_,_,pos,bad⟩
    exact ⟨_,⟨[],a,by simp,pos⟩,bad⟩

end Problem5.Work.Q054KCompleteness
