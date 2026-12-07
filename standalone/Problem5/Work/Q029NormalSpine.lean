import Problem5.Work.Q016Identity

namespace Problem5.Work.Q029NormalSpine

open Problem5
open Problem5.Positive
open Problem5.Work.Q001Basis
open Problem5.Work.Q016Identity
open Problem5.Work.Q013 (Beta substTerm)

/-! Q029: protect every application head with a vacuous positive cast.

The construction below is deliberately separate from Q016's `Client.fill`.
It keeps the erased subject unchanged while ensuring that every application
function is a marker call.  Filling all markers with bound variables then
produces a beta-normal ordinary head.
-/

private theorem signRename (t : Ty) (i j : Nat) (p : Bool) (r : Nat → Nat)
    (hr : ∀ k, r k = j ↔ k = i) :
    sameSign j p (t.rename r) = sameSign i p t := by
  induction t generalizing i j p r with
  | var k =>
    by_cases eq : k = i
    · subst k
      simp [Ty.rename, sameSign, (hr i).mpr rfl]
    · have ne : r k ≠ j := fun h => eq ((hr k).mp h)
      simp [Ty.rename, sameSign, bne, beq_eq_false_iff_ne.mpr eq,
        beq_eq_false_iff_ne.mpr ne]
  | arr _ _ ha hb =>
    simp [Ty.rename, sameSign, ha _ _ _ _ hr, hb _ _ _ _ hr]
  | mu b ih =>
    apply ih
    intro k
    cases k <;> simp [upRen, hr]

private theorem validRename (t : Ty) (r : Nat → Nat) :
    valid (t.rename r) = valid t := by
  induction t generalizing r with
  | var => rfl
  | arr _ _ ha hb => simp [Ty.rename, valid, ha, hb]
  | mu b ih =>
    simp only [Ty.rename, valid, ih]
    rw [signRename b 0 0 true (upRen r) (by intro k; cases k <;> simp [upRen])]

private theorem freshRename (t : Ty) (j : Nat) (p : Bool) (r : Nat → Nat)
    (hr : ∀ k, r k ≠ j) : sameSign j p (t.rename r) = true := by
  induction t generalizing j p r with
  | var k => simp [Ty.rename, sameSign, hr]
  | arr _ _ ha hb => simp [Ty.rename, sameSign, ha _ _ _ hr, hb _ _ _ hr]
  | mu b ih =>
    apply ih
    intro k
    cases k <;> simp [upRen, hr]

private theorem renameValid (a : Ty) (ok : valid a = true) (r : Nat → Nat) :
    valid (a.rename r) = true := by
  rw [validRename]
  exact ok

private def positiveLift (s : Nat → Ty) : Nat → Ty
  | 0 => .var 0
  | n+1 => (s n).rename Nat.succ

private theorem tySubVar (t : Ty) : t.subst Ty.var = t := by
  induction t with
  | var => rfl
  | arr _ _ ha hb => simp [Ty.subst, ha, hb]
  | mu b ih =>
    simp only [Ty.subst]
    congr 1
    change Ty.subst (positiveLift Ty.var) b = b
    have e : positiveLift Ty.var = Ty.var := by
      funext i
      cases i <;> rfl
    rw [e, ih]

private theorem tyRenSub (t : Ty) (r : Nat → Nat) (s : Nat → Ty) :
    (t.rename r).subst s = t.subst (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ ha hb => simp [Ty.rename, Ty.subst, ha, hb]
  | mu b ih =>
    simp only [Ty.rename, Ty.subst]
    change (Ty.subst (positiveLift s) (Ty.rename (upRen r) b)).mu =
      (Ty.subst (positiveLift (fun i => s (r i))) b).mu
    rw [ih (r := upRen r) (s := positiveLift s)]
    have e : (fun i => positiveLift s (upRen r i)) =
        positiveLift (fun i => s (r i)) := by
      funext i
      cases i <;> rfl
    rw [e]

private theorem unfoldLift (a : Ty) :
    unfoldBody (a.rename Nat.succ) = a := by
  unfold unfoldBody
  rw [tyRenSub]
  let s : Nat → Ty := fun
    | 0 => (a.rename Nat.succ).mu
    | n+1 => .var n
  change Ty.subst (fun i => s (Nat.succ i)) a = a
  have e : (fun i => s (Nat.succ i)) = Ty.var := by
    funext i
    cases i <;> rfl
  rw [e]
  exact tySubVar a

private theorem typedValid (h : Typed g c a) : valid a = true := by
  induction h with
  | var _ ok => exact ok
  | lam ok _ ih => exact Bool.and_eq_true_iff.mpr ⟨ok, ih⟩
  | app _ _ hf _ => exact (Bool.and_eq_true_iff.mp hf).2
  | call o _ ih =>
    obtain ⟨f,b,ok⟩ := o
    cases f
    · have hi : valid (.mu b) = true := by simpa [Slot.input] using ih
      simpa [Slot.output] using unfoldValid hi
    · simpa [Slot.output] using ok

private theorem vacuousWF (a : Ty) (ok : valid a = true) :
    valid (.mu (a.rename Nat.succ)) = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨renameValid a ok Nat.succ,
    freshRename a 0 true Nat.succ (fun _ => Nat.succ_ne_zero _)⟩

/-! A guarded client has a cast marker immediately below every application
function. Original Q016 calls are guarded recursively as well. -/

inductive Guarded : Client → Prop where
  | var (i : Nat) : Guarded (.var i)
  | lam {c : Client} : Guarded c → Guarded (.lam c)
  | app {f u : Client} (slot : Slot) :
      Guarded f → Guarded u → Guarded (.app (.call slot f) u)
  | call {o : Slot} {u : Client} : Guarded u → Guarded (.call o u)

private theorem protectedCast {g : List Ty} {f : Client} {a b : Ty}
    (h : Typed g f (.arr a b)) :
    ∃ (fo fu : Slot),
      Typed g (.call fo f) (.mu fo.body) ∧
      Typed g (.call fu (.call fo f)) (.arr a b) := by
  have ok := typedValid h
  let functionType : Ty := .arr a b
  let body := functionType.rename Nat.succ
  have wf : valid (.mu body) = true := vacuousWF functionType ok
  let fo : Slot := ⟨true, body, wf⟩
  let fu : Slot := ⟨false, body, wf⟩
  refine ⟨fo, fu, ?_, ?_⟩
  · apply Typed.call
    simpa [fo, Slot.input, body, unfoldLift] using h
  · have inner : Typed g (.call fo f) (.mu body) := by
      apply Typed.call
      simpa [fo, Slot.input, body, unfoldLift] using h
    have outer : Typed g (.call fu (.call fo f)) (Slot.output fu) := by
      exact .call fu (by
        simpa [fu, Slot.input, body, unfoldLift] using inner)
    simpa [fu, fo, Slot.output, Slot.input, body, unfoldLift] using outer

theorem protect (h : Typed g c a) :
    ∃ c', Typed g c' a ∧ c'.erase = c.erase ∧ Guarded c' := by
  induction h with
  | var atI ok => exact ⟨_, .var atI ok, rfl, .var _⟩
  | lam ok hm ih =>
    obtain ⟨c', hc, heq, hg⟩ := ih
    exact ⟨.lam c', .lam ok hc, by simp [Client.erase, heq], .lam hg⟩
  | app hf hu ihf ihu =>
    obtain ⟨cf, hcf, eqf, gf⟩ := ihf
    obtain ⟨cu, hcu, equ, gu⟩ := ihu
    obtain ⟨fo, fu, hfo, hfu⟩ := protectedCast hcf
    exact ⟨.app (.call fu (.call fo cf)) cu, .app hfu hcu,
      by simp [Client.erase, eqf, equ], .app fu (.call gf) gu⟩
  | call o hu ih =>
    obtain ⟨cu, hcu, equ, gu⟩ := ih
    exact ⟨.call o cu, .call o hcu, by simp [Client.erase, equ], .call gu⟩

/-! `Normal` is the syntax-level no-one-step-beta predicate. The structural
form is useful for proving it for filled guarded clients. -/

def Normal : Term → Prop
  | .var _ => True
  | .lam b => Normal b
  | .app f u => Normal f ∧ Normal u ∧ ∀ b, f ≠ .lam b

theorem normalNoBeta (h : Normal m) : ∀ {n}, ¬Beta m n := by
  induction m with
  | var =>
    intro n step
    cases step
  | lam b ih =>
    intro n step
    cases step with
    | lam step => exact ih h step
  | app f u ihf ihu =>
    intro n step
    cases step with
    | root => exact h.2.2 _ rfl
    | left step => exact ihf h.1 step
    | right step => exact ihu h.2.1 step

def redexCount : Term → Nat
  | .var _ => 0
  | .lam b => redexCount b
  | .app f u => redexCount f + redexCount u +
      match f with
      | .lam _ => 1
      | _ => 0

private theorem redexCountAppNoRoot {f u : Term}
    (no : ∀ b, f ≠ .lam b) :
    redexCount (.app f u) = redexCount f + redexCount u := by
  cases f with
  | var => rfl
  | lam b => exact False.elim (no _ rfl)
  | app f u => rfl

theorem normalRedexCount (h : Normal m) : redexCount m = 0 := by
  induction m with
  | var => rfl
  | lam b ih => exact ih h
  | app f u ihf ihu =>
    have hf := ihf h.1
    have hu := ihu h.2.1
    cases f with
    | var => simp [redexCount, hu]
    | lam b => exact False.elim (h.2.2 _ rfl)
    | app f u =>
      rw [redexCountAppNoRoot h.2.2]
      simp [hf, hu]

theorem feedSpineRedexCount (h : Normal m) (headLam : ∃ b, m = .lam b) :
    ∀ n, 0 < n → redexCount (feed n m) = 1 := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro _
      obtain ⟨b,rfl⟩ := headLam
      have hb : Normal b := h
      simp [feed, Term.identity, redexCount, normalRedexCount hb]
    | succ n =>
      intro hn
      have prev := ih (by omega)
      have no : ∀ b, feed (n+1) m ≠ .lam b := by
        intro b eq
        change Term.app (feed n m) Term.identity = .lam b at eq
        cases eq
      rw [show feed (n+1+1) m =
          .app (feed (n+1) m) Term.identity by rfl,
        redexCountAppNoRoot no]
      simp [Term.identity, redexCount, prev]

private theorem normalNest (n : Nat) (m : Term) (h : Normal m) :
    Normal (nest n m) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

private theorem fillNormal (h : Guarded c)
    (cover : ∀ o ∈ c.slots, ix o < budget) :
    Normal (c.fill depth budget ix) := by
  induction h generalizing depth with
  | var => simp [Client.fill, Normal]
  | lam h ih =>
    simp only [Client.fill]
    apply ih
    intro o ho
    exact cover o (by simpa [Client.slots] using ho)
  | @app f u slot hf hu ihf ihu =>
    have slotBound : ix slot < budget := cover slot (by simp [Client.slots])
    have fcover : ∀ o ∈ f.slots, ix o < budget := by
      intro o ho
      exact cover o (by simp [Client.slots, ho])
    have ucover : ∀ o ∈ u.slots, ix o < budget := by
      intro o ho
      exact cover o (by simp [Client.slots, ho])
    simp only [Client.fill, if_pos slotBound, Normal]
    refine ⟨?_, ihu ucover, ?_⟩
    · exact ⟨True.intro, ihf fcover, by intro b eq; cases eq⟩
    · intro b eq
      cases eq
  | @call o u hu ih =>
    have slotBound : ix o < budget := cover o (by simp [Client.slots])
    simp only [Client.fill, if_pos slotBound, Normal]
    exact ⟨True.intro, ih (fun s hs => cover s (by simp [Client.slots, hs])),
      by intro b eq; cases eq⟩

private theorem coversIndex' {o : Slot} {lib : List Slot} (mem : o ∈ lib) :
    lib[lib.idxOf o]? = some (o : Slot) := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

private theorem slotBoundOfCover {c : Client} {lib : List Slot} {ix : Slot → Nat}
    (cover : ∀ o ∈ c.slots, lib[ix o]? = some o) :
    ∀ o ∈ c.slots, ix o < lib.length := by
  intro o ho
  exact (List.getElem?_eq_some_iff.mp (cover o ho)).choose

theorem protectedHeadNormal (h : Typed [] c a) :
    ∃ (c' : Client) (lib : List Slot) (ix : Slot → Nat),
      Typed [] c' a ∧ c'.erase = c.erase ∧ Guarded c' ∧
      Normal (head c' lib ix) := by
  obtain ⟨c', hc, heq, hg⟩ := protect h
  let lib := c'.slots.eraseDups
  let ix := fun (o : Slot) => lib.idxOf o
  have cover : ∀ o ∈ c'.slots, lib[ix o]? = some o := by
    intro o ho
    have mem : o ∈ lib := List.mem_eraseDups.mpr ho
    exact coversIndex' mem
  have filled : Normal (c'.fill 0 lib.length ix) :=
    fillNormal (depth := 0) hg (slotBoundOfCover cover)
  refine ⟨c', lib, ix, hc, heq, hg, ?_⟩
  exact normalNest lib.length _ filled

/-! The direct library form keeps the exact recursive slots used to build the
normal body. It is the constructive intermediate that the fixed-observer
reduction can consume. -/

theorem normalLibraryBoundary (sr : SubjectReduction) : Target.Separation ↔
    ∃ (lib : List Slot) (a : Ty) (b : Term),
      Normal b ∧
      Ordinary [] (nest lib.length b) (telescope lib a) ∧
      Positive.HasType [] (feed lib.length (nest lib.length b)) a ∧
      ¬Omega.Typable (feed lib.length (nest lib.length b)) := by
  constructor
  · rintro ⟨m,⟨g,a,wf,hp⟩,no⟩
    obtain ⟨closed,p⟩ := closePositive hp wf
    obtain ⟨c,hc,eq⟩ := extract p
    obtain ⟨cp,hcp,eqp,hg⟩ := protect hc
    let lib := cp.slots.eraseDups
    let ix := fun (o : Slot) => lib.idxOf o
    have cover : ∀ o ∈ cp.slots, lib[ix o]? = some o := by
      intro o ho
      exact coversIndex' (List.mem_eraseDups.mpr ho)
    have hh := headOrdinary (lib := lib) (ix := ix) hcp cover
    let b := cp.fill 0 lib.length ix
    have normalB : Normal b := fillNormal (depth := 0) hg (slotBoundOfCover cover)
    have fail : ¬Omega.Typable (feed lib.length (nest lib.length b)) := by
      intro typed
      have closedTyped : Omega.Typable (closeTerm g.length m) := by
        have sourceEq : feed lib.length (nest lib.length b) =
            feed lib.length (head cp lib ix) := by
          simp [b, head]
        rw [sourceEq] at typed
        exact eq ▸ (eqp ▸ stepsKeep sr (recoverSource hcp lib ix) typed)
      exact no (openOfClosed closedTyped)
    refine ⟨lib, closed, b, normalB, ?_, ?_, fail⟩
    · simpa [b, head] using hh
    · simpa [b, head] using
        (feedPositive lib (Q002.toPositive (ordinaryUnfold hh)))
  · rintro ⟨lib,a,b,_,ordinary,positive,no⟩
    exact ⟨feed lib.length (nest lib.length b),
      ⟨[], a, by simp, positive⟩, no⟩

private theorem firstFailureNormal (lib : List Slot)
    (p : HasType [] m (telescope lib a))
    (good : Omega.Typable m)
    (bad : ¬Omega.Typable (feed lib.length m)) :
    ∃ n o z, n < lib.length ∧ o ∈ lib ∧
      HasType [] (feed n m) (.arr o.signature z) ∧
      Omega.Typable (feed n m) ∧
      ¬Omega.Typable (.app (feed n m) Term.identity) := by
  induction lib generalizing a with
  | nil => exact False.elim (bad good)
  | cons o os ih =>
    by_cases ok : Omega.Typable (feed os.length m)
    · exact ⟨os.length, o, a, by simp, by simp,
        feedPositive os p, ok, bad⟩
    · obtain ⟨n,s,z,lt,mem,typed,pre,next⟩ :=
        ih (a := .arr o.signature a) p ok
      exact ⟨n,s,z,by simp; omega,List.mem_cons_of_mem o mem,
        typed,pre,next⟩

/-! Every separator has a first failing identity prefix whose ordinary head
is beta-normal. The positive and target judgments still concern the identical
literal subject; only the erased head is reconstructed with cast markers. -/

theorem normalIdentityBoundary (sr : SubjectReduction) : Target.Separation ↔
    ∃ h a n, ∃ (o : Slot) (z : Ty),
      Normal h ∧ Ordinary [] h a ∧
      HasType [] (feed n h) (.arr o.signature z) ∧
      Omega.Typable (feed n h) ∧
      ¬Omega.Typable (.app (feed n h) Term.identity) := by
  constructor
  · rintro ⟨m,⟨g,a,wf,hp⟩,no⟩
    obtain ⟨b,p⟩ := closePositive hp wf
    obtain ⟨c,hc,eq⟩ := extract p
    obtain ⟨cp,hcp,eqp,hg⟩ := protect hc
    let lib := cp.slots.eraseDups
    let ix := fun (o : Slot) => lib.idxOf o
    have cover : ∀ o ∈ cp.slots, lib[ix o]? = some o := by
      intro o ho
      exact coversIndex' (List.mem_eraseDups.mpr ho)
    have hh := headOrdinary (lib := lib) (ix := ix) hcp cover
    have filled : Normal (cp.fill 0 lib.length ix) :=
      fillNormal (depth := 0) hg (slotBoundOfCover cover)
    have hn : Normal (head cp lib ix) := normalNest lib.length _ filled
    have fail : ¬Omega.Typable (feed lib.length (head cp lib ix)) := by
      intro typed
      have closed : Omega.Typable (closeTerm g.length m) :=
        eq ▸ (eqp ▸ stepsKeep sr (recoverSource hcp lib ix) typed)
      exact no (openOfClosed closed)
    obtain ⟨n,o,z,_,_,hnp,yes,last⟩ :=
      firstFailureNormal lib (Q002.toPositive (ordinaryUnfold hh))
        (Q002.unfoldOnlyTypable (ordinaryUnfold hh)) fail
    exact ⟨head cp lib ix, _, n, o, z, hn, hh, hnp, yes, last⟩
  · rintro ⟨h,_,n,o,z,_,_,positive,_,no⟩
    exact ⟨_, ⟨[], _, by simp, .app positive (identityAtSlot o)⟩, no⟩

end Problem5.Work.Q029NormalSpine
