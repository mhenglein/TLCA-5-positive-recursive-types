import Problem5.Work.Q016Identity
import Problem5.Work.Q012Clients

namespace Problem5.Work.Q019FixedType

open Q016Identity Q001Basis
open Positive (HasType)
abbrev P := Q012Clients.polyId

/-- Keep the first n marker variables. Erase a call until its variable is available. -/
def paint (depth n : Nat) (ix : Slot → Nat) : Client → Term
  | .var i => .var i
  | .lam b => .lam (paint (depth+1) n ix b)
  | .app f u => .app (paint depth n ix f) (paint depth n ix u)
  | .call o u => if ix o < n then .app (.var (depth+ix o)) (paint depth n ix u)
      else paint depth n ix u

private theorem paintZero (c : Client) (d : Nat) (ix : Slot → Nat) :
    paint d 0 ix c = c.erase := by
  induction c generalizing d <;> simp_all [paint,Client.erase]

private theorem grow (c : Client) (d n : Nat) (ix : Slot → Nat) :
    Q012.Marked id (d+n) (paint d n ix c) (paint d (n+1) ix c) := by
  induction c generalizing d with
  | var => exact .var
  | lam b ih =>
    apply Q012.Marked.lam
    have e : upRen id = id := by funext i; cases i <;> rfl
    rw [e, show d+n+1 = (d+1)+n by omega]
    exact ih (d+1)
  | app f u left right => exact .app (left d) (right d)
  | call o u ih =>
    by_cases small : ix o < n
    · simp only [paint, if_pos small, if_pos (show ix o < n+1 by omega)]
      exact .app .var (ih d)
    · by_cases e : ix o = n
      · simp only [paint, e, Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true]
        exact .mark (ih d)
      · simp only [paint, if_neg small, if_neg (show ¬ ix o < n+1 by omega)]
        exact ih d

private theorem paintFill (c : Client) (d n : Nat) (ix : Slot → Nat)
    (cover : ∀ o ∈ c.slots, ix o < n) : paint d n ix c = c.fill d n ix := by
  induction c generalizing d with
  | var => rfl
  | lam c ih => exact congrArg Term.lam (ih (d+1) cover)
  | app f u hf hu =>
    simp only [paint, Client.fill, hf d (fun o mem => cover o (List.mem_append_left _ mem)),
      hu d (fun o mem => cover o (List.mem_append_right _ mem))]
  | call o u ih =>
    have lt := cover o (by simp [Client.slots])
    simp only [paint, Client.fill, if_pos lt, ih d (fun s mem => cover s (List.mem_cons_of_mem o mem))]

/-- Replay a target typing under any number of shared P-typed markers. -/
theorem replay (h : Omega.HasType d [] c.erase a) (n : Nat) (ix : Slot → Nat) :
    Omega.HasType d (List.replicate n P) (paint 0 n ix c) a := by
  induction n with
  | zero => simpa only [paintZero, List.replicate_zero] using h
  | succ n ih =>
    apply Q012.marksType ih (grow c 0 n ix)
    · intro i b e
      have lt := (List.getElem?_eq_some_iff.mp e).choose
      simp only [List.length_replicate] at lt
      simpa [List.getElem?_replicate, lt, show i < n+1 by omega] using e
    · simp

private theorem quantifyEmpty (h : Omega.HasType d [] m a) : ∃ b, Omega.HasType [] [] m b := by
  induction d generalizing a with
  | nil => exact ⟨_,h⟩
  | cons k d ih => exact ih (.gen h)

/-- Close both contexts for an already closed target subject. -/
theorem closedTarget (hs : InScope 0 m) (h : Omega.Typable m) :
    ∃ a, Omega.HasType [] [] m a := by
  obtain ⟨_,_,_,_,p⟩ := h
  exact quantifyEmpty (restrictTerm (g' := []) p hs (by omega))

private theorem pKind : Omega.HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem idP : Omega.HasType d g Term.identity P := by
  exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private def discard : Term := .lam Term.identity

private theorem dropTyped (h : Omega.HasType d g m a) :
    Omega.HasType d g (.app discard m) P := .app (.lam (Q012.resultKind h) idP) h

def pArrows : Nat → Omega.Ty
  | 0 => P
  | n+1 => .arr P (pArrows n)

private theorem abstractP (n : Nat) (h : Omega.HasType d (List.replicate n P) m P) :
    Omega.HasType d [] (nest n m) (pArrows n) := by
  have aux (k : Nat) (g : List Omega.Ty) (body : Term)
      (p : Omega.HasType d (List.replicate k P ++ g) body P) :
      Omega.HasType d g (nest k body) (pArrows k) := by
    induction k generalizing g with
    | zero => exact p
    | succ k ih =>
      apply Omega.HasType.lam pKind
      apply ih
      simpa [List.replicate_succ', List.append_assoc] using p
  exact aux n [] m (by simpa using h)

/-- The result eraser is a literal lambda; its argument must have a typing. -/
def test (n : Nat) (ix : Slot → Nat) (c : Client) :=
  nest n (.app discard (paint 0 n ix c))

/-- If the result eraser contracts first, every test has the same reduct for
    its arity. Its rejected typing cannot be inferred from that reduct. -/
theorem eraseTest (n : Nat) (ix : Slot → Nat) (c : Client) :
    Q013.Beta (test n ix c) (nest n Term.identity) := by
  have under (k : Nat) {u v : Term} (step : Q013.Beta u v) : Q013.Beta (nest k u) (nest k v) := by
    induction k with
    | zero => exact step
    | succ k ih => exact .lam ih
  exact under n (Q013.Beta.root (b := Term.identity) (a := paint 0 n ix c))

theorem testOfTarget (hc : Typed [] c a) (good : Omega.Typable c.erase) (n : Nat) (ix : Slot → Nat) :
    Omega.HasType [] [] (test n ix c) (pArrows n) := by
  obtain ⟨_,t⟩ := closedTarget (scopeOfPositive (eraseTyped hc)) good
  exact abstractP n (dropTyped (replay t n ix))

private def wrapped (c : Client) : Client := .app (.lam (.lam (.var 0))) c
private abbrev answer := Positive.Ty.arr (.var 0) (.var 0)

private theorem wrappedTyped (hc : Typed [] c a) : Typed [] (wrapped c) answer :=
  .app (.lam (Q001Basis.resultValid (eraseTyped hc)) (.lam rfl (.var rfl rfl))) hc

private theorem asHead (c : Client) (lib : List Slot) (ix : Slot → Nat)
    (fits : ∀ o ∈ c.slots, ix o < lib.length) :
    head (wrapped c) lib ix = test lib.length ix c := by
  simp only [head, test, wrapped, Client.fill, ← paintFill c 0 lib.length ix fits]
  rfl

/-- Precise slot declarations also give a simple typing of the test head. -/
theorem ordinaryTest (hc : Typed [] c a) (cover : ∀ o ∈ c.slots, lib[ix o]? = some o) :
    Ordinary [] (test lib.length ix c) (telescope lib (.arr (.var 0) (.var 0))) := by
  have h := headOrdinary (lib := lib) (ix := ix) (wrappedTyped hc) (by
    intro o mem
    apply cover o
    simpa [wrapped, Client.slots] using mem)
  rwa [asHead c lib ix (fun o mem => (List.getElem?_eq_some_iff.mp (cover o mem)).choose)] at h

private theorem applyP (k n : Nat) (h : Omega.HasType d g m (pArrows (n+k))) :
    Omega.HasType d g (feed k m) (pArrows n) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [show n+(k+1) = (n+1)+k by omega] at h
    exact .app (ih (n+1) h) idP

private def label : Slot := ⟨false,.arr (.var 1) (.var 0),rfl⟩

theorem targetOfTest (sr : SubjectReduction) (hc : Typed [] c a) (n : Nat) (ix : Slot → Nat)
    (fits : ∀ o ∈ c.slots, ix o < n) (typed : Omega.HasType [] [] (test n ix c) (pArrows n)) :
    Omega.Typable c.erase := by
  let lib := List.replicate n label
  have len : lib.length = n := List.length_replicate
  have matchHead : head (wrapped c) lib ix = test n ix c := by
    rw [asHead c lib ix (by simpa only [len] using fits), len]
  have full := applyP n 0 (by simpa only [Nat.zero_add] using typed)
  have steps := recoverSource (wrappedTyped hc) lib ix
  rw [matchHead,len] at steps
  have exposed := stepsKeep sr steps ⟨[],[],_,by simp,full⟩
  have hs := scopeOfPositive (eraseTyped hc)
  have hd : InScope 0 discard := by change 0 < 2; decide
  obtain ⟨a,_,_,arg⟩ := (closedInterface hd hs).mp exposed
  exact ⟨[],[],a,by simp,arg⟩

/-- Failure at the single prescribed type is an unconditional separator certificate. -/
theorem separationOfFailedTest (hc : Typed [] c a) (n : Nat) (ix : Slot → Nat)
    (bad : ¬Omega.HasType [] [] (test n ix c) (pArrows n)) : Target.Separation :=
  ⟨c.erase,⟨[],a,by simp,eraseTyped hc⟩,fun h => bad (testOfTarget hc h n ix)⟩

/-- Over all positively typed clients, a single closed P→P judgment suffices. -/
theorem fixedTypeCriterion (sr : SubjectReduction) : Target.Separation ↔
    ∃ c a, Typed [] c a ∧ ¬Omega.HasType [] [] (test 1 (fun _ => 0) c) (.arr P P) := by
  constructor
  · rintro ⟨m,⟨g,a,wf,hp⟩,bad⟩
    obtain ⟨_,p⟩ := closePositive hp wf
    obtain ⟨c,hc,eq⟩ := extract p
    refine ⟨c,_,hc,fun h => ?_⟩
    have t := targetOfTest sr hc 1 (fun _ => 0) (by intros; decide) h
    rw [eq] at t
    exact bad (openOfClosed t)
  · rintro ⟨c,_,hc,no⟩
    exact separationOfFailedTest hc 1 (fun _ => 0) no

/-- With two separate direction markers the test head is ordinary and its target
    judgment is fixed to P→P→P. Both choices for the outer direction work. -/
theorem oneBodyFixed (sr : SubjectReduction) (hc : Typed [] c a) (only : OneBody b c)
    (ok : Positive.valid (.mu b) = true) (first : Bool) :
    let ix := fun o : Slot => if o.fold = first then 1 else 0
    Ordinary [] (test 2 ix c) (.arr (operation b ok first).signature
      (.arr (operation b ok (!first)).signature (.arr (.var 0) (.var 0)))) ∧
      (Omega.Typable c.erase ↔ Omega.HasType [] [] (test 2 ix c) (.arr P (.arr P P))) := by
  let ix := fun o : Slot => if o.fold = first then 1 else 0
  let lib := [operation b ok (!first),operation b ok first]
  have cover : ∀ o ∈ c.slots, lib[ix o]? = some o := by
    intro o mem
    obtain ⟨f,t,v⟩ := o
    have eq : t = b := only _ mem
    subst t
    cases first <;> cases f <;> rfl
  refine ⟨ordinaryTest hc cover,fun t => testOfTarget hc t 2 ix,?_⟩
  exact targetOfTest sr hc 2 ix (fun o mem => (List.getElem?_eq_some_iff.mp (cover o mem)).choose)

end Problem5.Work.Q019FixedType
