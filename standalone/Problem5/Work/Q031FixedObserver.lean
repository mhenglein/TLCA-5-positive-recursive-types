import Problem5.Work.Q030SpineAssignments
import Problem5.Work.Q029NormalSpine

namespace Problem5.Work.Q031FixedObserver

open Q001Basis Q013 Q016Identity
open Q027NormalTest (P Normal)

/-- z occurs only in the application z h. All further arguments are literal I. -/
def client (n : Nat) (h : Term) := Term.lam (feed n (.app (.var 0) h))
def observer := Term.lam (.app (.var 0) Term.identity)

private theorem substScoped (m : Term) (sc : InScope n m) (agree : ∀ i, i < n → s i = .var i) :
    substTerm s m = m := by
  induction m generalizing n s with
  | var i => exact agree i sc
  | app f u hf hu => simp only [substTerm, hf sc.1 agree, hu sc.2 agree]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih sc
    intro i lt
    cases i with
    | zero => rfl
    | succ i => simp [agree i (Nat.lt_of_succ_lt_succ lt), renameTerm]

private theorem substFeed (n : Nat) (m : Term) (s : Nat → Term) :
    substTerm s (feed n m) = feed n (substTerm s m) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Term.app · Term.identity) ih

private theorem feedStep (n : Nat) (red : Beta f g) : Beta (feed n f) (feed n g) := by
  induction n with
  | zero => exact red
  | succ n ih => exact .left ih

theorem clientReductions (sc : InScope 0 h) :
    Beta (.app (client n h) Term.identity) (feed n (.app Term.identity h)) ∧
    Beta (feed n (.app Term.identity h)) (feed n h) := by
  refine ⟨?_, feedStep n (Beta.root (b := .var 0))⟩
  have root := Beta.root (b := feed n (.app (.var 0) h)) (a := Term.identity)
  rwa [substFeed, substTerm, substTerm, substScoped h sc (by omega)] at root

theorem observerStep (v : Term) : Beta (.app observer v) (.app v Term.identity) :=
  Beta.root

private theorem normalFeed (n : Nat) (h : Normal f) (neutral : ∀ b, f ≠ .lam b) :
    Normal (feed n f) ∧ ∀ b, feed n f ≠ .lam b := by
  induction n with
  | zero => exact ⟨h,neutral⟩
  | succ n ih =>
    exact ⟨Q027NormalTest.normalApp ih.1 ih.2 (Q027NormalTest.normalLam Q027NormalTest.normalVar), by simp [feed]⟩

theorem clientNormal (hn : Normal h) : Normal (client n h) := by
  apply Q027NormalTest.normalLam
  exact (normalFeed n (Q027NormalTest.normalApp Q027NormalTest.normalVar (by simp) hn) (by simp)).1

theorem observerNormal : Normal observer :=
  Q027NormalTest.normalLam (Q027NormalTest.normalApp Q027NormalTest.normalVar (by simp)
    (Q027NormalTest.normalLam Q027NormalTest.normalVar))

/-- Each redex at the root has exactly one beta-reduct, even under full reduction. -/
theorem uniqueObserverStep (hv : Normal v) : Beta (.app observer v) r ↔ r = .app v Term.identity := by
  constructor
  · intro red
    cases red with
    | root => rfl
    | left h => exact False.elim (observerNormal _ h)
    | right h => exact False.elim (hv _ h)
  · rintro rfl; exact observerStep v

/-- Count the free occurrences of an index, including underneath further lambdas. -/
def occurrences (i : Nat) : Term → Nat
  | .var j => if i = j then 1 else 0
  | .lam b => occurrences (i+1) b
  | .app f u => occurrences i f + occurrences i u

private theorem outside (m : Term) (sc : InScope n m) (lt : n ≤ i) : occurrences i m = 0 := by
  induction m generalizing n i with
  | var j =>
    change j < n at sc
    simp [occurrences, show i ≠ j by omega]
  | lam b ih => exact ih sc (Nat.succ_le_succ lt)
  | app _ _ hf hu => simp [occurrences, hf sc.1 lt, hu sc.2 lt]

theorem usedOnce (sc : InScope 0 h) :
    occurrences 0 (feed n (.app (.var 0) h)) = 1 := by
  induction n with
  | zero => simp [feed,occurrences,outside h sc (Nat.le_refl 0)]
  | succ n ih => simpa [feed,occurrences,Term.identity] using ih

private theorem ordinaryAppend (h : Ordinary g m a) (extra : List Positive.Ty) :
    Ordinary (g ++ extra) m a := by
  induction h with
  | var atI ok =>
    have lt := (List.getElem?_eq_some_iff.mp atI).choose
    exact .var (by rwa [List.getElem?_append_left lt]) ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ ihf ihu => exact .app ihf ihu

private abbrev atom := Positive.Ty.var 0
private abbrev idTy := Positive.Ty.arr atom atom
private def tailType : Nat → Positive.Ty
  | 0 => atom
  | n+1 => .arr idTy (tailType n)

private theorem tailValid (n : Nat) : Positive.valid (tailType n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem ordinaryFeed (n k : Nat) (h : Ordinary g m (tailType (k+n))) :
    Ordinary g (feed n m) (tailType k) := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih =>
    rw [show k+(n+1) = (k+1)+n by omega] at h
    exact .app (ih (k+1) h) (.lam rfl (.var rfl rfl))

theorem clientOrdinary (hh : Ordinary [] h a) (n : Nat) :
    Ordinary [] (client n h) (.arr (.arr a (tailType n)) atom) := by
  have ka := Q001Basis.resultValid (Q002.toPositive (ordinaryUnfold hh))
  have input : Positive.valid (.arr a (tailType n)) = true := by simp [Positive.valid,ka,tailValid]
  apply Ordinary.lam input
  apply ordinaryFeed n 0
  rw [Nat.zero_add]
  exact .app (.var rfl input) (ordinaryAppend hh [_])

theorem observerOrdinary : Ordinary [] observer (.arr (.arr idTy atom) atom) :=
  .lam rfl (.app (.var rfl rfl) (.lam rfl (.var rfl rfl)))

private theorem feedPositiveIn (lib : List Slot) (hp : Positive.HasType g m (telescope lib a)) :
    Positive.HasType g (feed lib.length m) a := by
  induction lib generalizing a with
  | nil => exact hp
  | cons o os ih => exact .app (ih hp) (identityAtSlot o)

/-- The last supplied I uses the ordinary endomorphism on the head's source type. -/
theorem positiveClient (hh : Ordinary [] h (telescope lib a)) :
    let s := telescope lib a
    Positive.HasType [] (client lib.length h) (.arr (.arr s s) a) ∧
    Positive.HasType [] (.app (client lib.length h) Term.identity) a ∧
    Positive.HasType [] (.app observer (client lib.length h)) a := by
  intro s
  have ks : Positive.valid s = true := Q001Basis.resultValid (Q002.toPositive (ordinaryUnfold hh))
  have ke : Positive.valid (.arr s s) = true := by simp [Positive.valid,ks]
  have kA := Q001Basis.resultValid (feedPositive lib (Q002.toPositive (ordinaryUnfold hh)))
  have typed : Positive.HasType [] (client lib.length h) (.arr (.arr s s) a) := by
    apply Positive.HasType.lam ke
    apply feedPositiveIn lib
    exact .app (.var rfl ke) (Q002.toPositive (ordinaryUnfold (ordinaryAppend hh [_])))
  have ident {g} : Positive.HasType g Term.identity (.arr s s) := .lam ks (.var rfl ks)
  have kt : Positive.valid (.arr (.arr s s) a) = true := by simp [Positive.valid,ks,kA]
  exact ⟨typed,.app typed ident,.app (.lam kt (.app (.var rfl kt) ident)) typed⟩

private theorem markSame (m : Term) (c : Nat) : Q012.Marked id c m m := by
  induction m generalizing c with
  | var => exact .var
  | lam b ih =>
    apply Q012.Marked.lam
    have eq : upRen id = id := by funext i; cases i <;> rfl
    rw [eq]; exact ih _
  | app f u hf hu => exact .app (hf _) (hu _)

private theorem markHead (n : Nat) (h : Term) :
    Q012.Marked id 0 (feed n h) (feed n (.app (.var 0) h)) := by
  induction n with
  | zero => exact .mark (markSame h 0)
  | succ n ih => exact .app ih (markSame Term.identity 0)

private theorem scopeFeed (sc : InScope 0 h) (n : Nat) : InScope 0 (feed n h) := by
  induction n with
  | zero => exact sc
  | succ n ih => exact ⟨ih, by change 0 < 1; decide⟩

/-- On a protected head one specified P domain is complete for an existential output. -/
theorem principalMarker (sc : InScope 0 h) :
    Omega.Typable (feed n h) ↔ ∃ t, Omega.HasType [] [] (client n h) (.arr P t) := by
  constructor
  · intro typed
    obtain ⟨t,ht⟩ := Q019FixedType.closedTarget (scopeFeed sc n) typed
    refine ⟨t,.lam (.all (.arr (.var rfl) (.var rfl))) ?_⟩
    exact Q012.marksType ht (markHead n h) (by simp) rfl
  · rintro ⟨_,v⟩
    obtain ⟨s,t⟩ := clientReductions (n := n) sc
    exact stepsKeep Q015Reduction.typableSubjectReduction (.next s (.next t .refl))
      ⟨[],[],_,by simp,.app v Omega.polymorphicIdentity⟩

/-- Ordinary simple types here contain only atoms and arrows. -/
inductive SimplyTyped : List Q014Translation.SimpleTy → Term → Q014Translation.SimpleTy → Prop where
  | var : g[i]? = some a → SimplyTyped g (.var i) a
  | lam : SimplyTyped (a :: g) m b → SimplyTyped g (.lam m) (.arr a b)
  | app : SimplyTyped g f (.arr a b) → SimplyTyped g u a → SimplyTyped g (.app f u) b

private def simple : Positive.Ty → Q014Translation.SimpleTy
  | .arr a b => .arr (simple a) (simple b)
  | _ => .atom 0

/-- Replace each opaque recursive type by the same ordinary atom throughout the derivation. -/
theorem simplyTypedOfOrdinary (h : Ordinary g m a) : SimplyTyped (g.map simple) m (simple a) := by
  induction h with
  | var atI _ => exact .var (by simp [atI])
  | lam _ _ ih => exact .lam ih
  | app _ _ f u => exact .app f u

private theorem nestNormal (n : Nat) (b : Term) (hn : Q029NormalSpine.Normal b) :
    Normal (nest n b) := by
  induction n with
  | zero => exact fun _ h => Q029NormalSpine.normalNoBeta hn h
  | succ n ih => exact Q027NormalTest.normalLam ih

private theorem faithful {n : Nat} (sc : InScope 0 h) :
    Omega.Typable (.app (client n h) Term.identity) ↔ Omega.Typable (feed n h) := by
  constructor
  · intro ht
    obtain ⟨s,t⟩ := clientReductions (n := n) sc
    exact stepsKeep Q015Reduction.typableSubjectReduction (.next s (.next t .refl)) ht
  · intro ht
    obtain ⟨_,v⟩ := (principalMarker sc).mp ht
    exact ⟨[],[],_,by simp,.app v Omega.polymorphicIdentity⟩

/-- The sole argument is I. The operator is closed, simply typed and normal.
    It uses its parameter once, and accepts a plain positive endomorphism. -/
theorem singleIdentity : Target.Separation ↔
    ∃ b j s a, occurrences 0 b = 1 ∧ Normal (.lam b) ∧ SimplyTyped [] (.lam b) j ∧
      Positive.HasType [] (.lam b) (.arr (.arr s s) a) ∧ ¬Omega.Typable (.app (.lam b) Term.identity) := by
  constructor
  · intro sep
    obtain ⟨lib,a,b,hn,hh,_,no⟩ :=
      (Q029NormalSpine.normalLibraryBoundary (@Q015Reduction.typableSubjectReduction)).mp sep
    have sc := scopeOfPositive (Q002.toPositive (ordinaryUnfold hh))
    obtain ⟨positive,_,_⟩ := positiveClient hh
    exact ⟨_,_,_,a,usedOnce sc,clientNormal (nestNormal _ _ hn),simplyTypedOfOrdinary (clientOrdinary hh _),
      positive,fun ht => no ((faithful sc).mp ht)⟩
  · rintro ⟨b,_,s,a,_,_,_,pos,no⟩
    have ks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (resultValid pos)).1).1
    exact ⟨_,⟨[],a,by simp,.app pos (.lam ks (.var rfl ks))⟩,no⟩

/-- A fixed closed simply typed observer suffices. Its argument is closed,
    beta-normal and simply typed, with one use of the outer bound variable. -/
theorem fixedObserver : Target.Separation ↔
    ∃ b j a, occurrences 0 b = 1 ∧ Normal (.lam b) ∧ SimplyTyped [] (.lam b) j ∧
      Positive.HasType [] (.app observer (.lam b)) a ∧ ¬Omega.Typable (.app observer (.lam b)) := by
  constructor
  · intro sep
    obtain ⟨b,j,s,a,once,hn,st,pos,no⟩ := singleIdentity.mp sep
    have kt := resultValid pos
    have ks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kt).1).1
    have ident {g} : Positive.HasType g Term.identity (.arr s s) := .lam ks (.var rfl ks)
    exact ⟨b,j,a,once,hn,st,.app (.lam kt (.app (.var rfl kt) ident)) pos,
      fun ht => no (Q015Reduction.typableSubjectReduction (observerStep _) ht)⟩
  · rintro ⟨b,_,a,_,_,_,pos,no⟩
    exact ⟨_,⟨[],a,by simp,pos⟩,no⟩

/-- For the generated operator, testing the single input P loses no possible typing of V I. -/
theorem completeMarkerCriterion : Target.Separation ↔
    ∃ (lib : List Slot) (a : Positive.Ty) (h : Term),
      Normal h ∧ Ordinary [] h (telescope lib a) ∧
      ¬∃ t, Omega.HasType [] [] (client lib.length h) (.arr P t) := by
  constructor
  · intro sep
    obtain ⟨lib,a,b,hn,hh,_,bad⟩ :=
      (Q029NormalSpine.normalLibraryBoundary (@Q015Reduction.typableSubjectReduction)).mp sep
    have sc := scopeOfPositive (Q002.toPositive (ordinaryUnfold hh))
    exact ⟨lib,a,_,nestNormal _ _ hn,hh,fun v => bad ((principalMarker sc).mpr v)⟩
  · rintro ⟨lib,a,h,_,hh,no⟩
    have ph := Q002.toPositive (ordinaryUnfold hh)
    exact ⟨_,⟨[],a,by simp,feedPositive lib ph⟩,fun ht => no ((principalMarker (scopeOfPositive ph)).mp ht)⟩

/-- In an equivalent test, B is normal and only its one constructor context is unknown. -/
theorem normalBodyAssignments : Target.Separation ↔
    ∃ (lib : List Slot) (a : Positive.Ty) (b : Term), Q029NormalSpine.Normal b ∧
      Ordinary [] (nest lib.length b) (telescope lib a) ∧
      ¬∃ g v, g.length = lib.length ∧
        (∀ t ∈ g, Omega.HasKind [] t .star ∧ IdentitySpectrum.admissible [] t) ∧ Omega.HasType [] g b v := by
  rw [Q029NormalSpine.normalLibraryBoundary (@Q015Reduction.typableSubjectReduction)]
  constructor
  · rintro ⟨lib,a,b,hn,hh,pos,no⟩
    exact ⟨lib,a,b,hn,hh,fun h => no ((Q030SpineAssignments.identityAssignments (scopeOfPositive pos)).mpr h)⟩
  · rintro ⟨lib,a,b,hn,hh,no⟩
    have pos := feedPositive lib (Q002.toPositive (ordinaryUnfold hh))
    exact ⟨lib,a,b,hn,hh,pos,fun h => no ((Q030SpineAssignments.identityAssignments (scopeOfPositive pos)).mp h)⟩

private def mask (tag : Term) := Term.lam (.lam (.app (.app tag (.var 1)) (.var 1)))
private abbrev tripleAtom := Positive.Ty.arr atom (.arr atom atom)
private abbrev join := Positive.Ty.arr tripleAtom (.arr tripleAtom atom)

/-- A normal simple head whose two marker positions expose W W when fed I. -/
def badHead := Term.lam (.lam (.app (.app (.var 0) (mask (.var 3))) (mask (.var 3))))

theorem badHeadOrdinary : Ordinary [] badHead (.arr tripleAtom (.arr join atom)) := by
  have half : Ordinary [join,tripleAtom] (mask (.var 3)) tripleAtom :=
    .lam rfl (.lam rfl (.app (.app (.var rfl rfl) (.var rfl rfl)) (.var rfl rfl)))
  exact .lam rfl (.lam rfl (.app (.app (.var rfl rfl) half) half))

theorem badHeadNormal : Normal badHead := by
  have hn : Q029NormalSpine.Normal badHead := by simp [badHead,mask,Q029NormalSpine.Normal]
  exact fun _ red => Q029NormalSpine.normalNoBeta hn red

theorem badFeed : Steps (feed 2 badHead) Q028PrefixObstruction.pair := by
  let d := mask Term.identity
  let second := Term.lam (.app (.app (.var 0) d) d)
  have s : Beta (.app badHead Term.identity) second := .root
  have t : Beta (.app second Term.identity) (.app (.app Term.identity d) d) := .root
  have w : Beta d Q013.witness := .lam (.lam (.left (Beta.root (b := .var 0) (a := .var 1))))
  exact .next (.left s) (.next t (.next (.left (Beta.root (b := .var 0) (a := d)))
    (appSteps (.next w .refl) (.next w .refl))))

/-- The observer already fails unrestricted target typability on a normal simply typed input.
    This control also fails the positive graph check recorded with the attempt. -/
theorem badObserver : ¬Omega.Typable (.app observer (client 2 badHead)) := by
  intro ht
  have sc := scopeOfPositive (Q002.toPositive (ordinaryUnfold badHeadOrdinary))
  have spine := (faithful sc).mp (Q015Reduction.typableSubjectReduction (observerStep _) ht)
  exact Q028PrefixObstruction.pairUntypable (stepsKeep Q015Reduction.typableSubjectReduction badFeed spine)

theorem goodObserver :
    Positive.HasType [] (.app observer (client 0 Term.identity)) idTy ∧
    Omega.HasType [] [] (.app observer (client 0 Term.identity)) P := by
  have ord : Ordinary [] Term.identity idTy := .lam rfl (.var rfl rfl)
  have kp : Omega.HasKind [] P .star := .all (.arr (.var rfl) (.var rfl))
  have idp {g} : Omega.HasType [] g Term.identity P := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have positive := positiveClient (lib := []) ord
  have marked : Omega.HasType [] [] (client 0 Term.identity) (.arr P P) :=
    .lam kp ((Q017IdentityTypes.saturatedMarker (i := 0) (g := [P]) rfl).mpr idp)
  exact ⟨positive.2.2, .app (.lam (.arr kp kp) (.app (.var rfl (.arr kp kp)) idp)) marked⟩

end Problem5.Work.Q031FixedObserver
