import Problem5.Work.Q001Basis
import Problem5.Work.Q012

namespace Problem5.Work.Q016Identity
open Positive Q001Basis
open Q013 (Beta substTerm renameTerm)

/-- The same slot is shared at every occurrence of a direction and recursive body. -/
structure Slot where
  fold : Bool
  body : Ty
  ok : valid (.mu body) = true
  deriving DecidableEq

def Slot.input (o : Slot) := if o.fold then unfoldBody o.body else .mu o.body
def Slot.output (o : Slot) := if o.fold then .mu o.body else unfoldBody o.body
def Slot.signature (o : Slot) := Ty.arr o.input o.output

private theorem slotValid (o : Slot) : valid o.signature = true := by
  cases o with | mk f b ok =>
    cases f
    · exact Bool.and_eq_true_iff.mpr ⟨ok, Q001Basis.unfoldValid ok⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Q001Basis.unfoldValid ok, ok⟩

theorem identityAtSlot (o : Slot) : HasType g Term.identity o.signature := by
  obtain ⟨f,b,ok⟩ := o
  cases f
  · exact .lam ok (.unfold (.var rfl ok))
  · exact .lam (Q001Basis.unfoldValid ok) (.fold ok (.var rfl (Q001Basis.unfoldValid ok)))

/-- Ordinary arrow assignment. A μ-headed type can occur as an opaque atom. -/
inductive Ordinary : List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → Ordinary g (.var i) a
  | lam : valid a = true → Ordinary (a :: g) m b → Ordinary g (.lam m) (.arr a b)
  | app : Ordinary g f (.arr a b) → Ordinary g u a → Ordinary g (.app f u) b

theorem ordinaryUnfold (h : Ordinary g m a) : Q002.UnfoldOnly g m a := by
  induction h with
  | var atI ok => exact .var atI ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ f u => exact .app f u

theorem ordinaryFold (h : Ordinary g m a) : Q012.FoldOnly g m a := by
  induction h with
  | var atI ok => exact .var atI ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ f u => exact .app f u

inductive Client where
  | var (i : Nat)
  | lam (body : Client)
  | app (fn arg : Client)
  | call (o : Slot) (arg : Client)

def Client.erase : Client → Term
  | .var i => .var i
  | .lam b => .lam b.erase
  | .app f u => .app f.erase u.erase
  | .call _ u => u.erase

def Client.slots : Client → List Slot
  | .var _ => []
  | .lam b => b.slots
  | .app f u => f.slots ++ u.slots
  | .call o u => o :: u.slots

inductive Typed : List Ty → Client → Ty → Prop where
  | var : g[i]? = some a → valid a = true → Typed g (.var i) a
  | lam : valid a = true → Typed (a :: g) m b → Typed g (.lam m) (.arr a b)
  | app : Typed g f (.arr a b) → Typed g u a → Typed g (.app f u) b
  | call (o : Slot) : Typed g u o.input → Typed g (.call o u) o.output

theorem extract (h : HasType g m a) : ∃ c, Typed g c a ∧ c.erase = m := by
  induction h with
  | var atI ok => exact ⟨_, .var atI ok, rfl⟩
  | lam ok _ ih =>
    obtain ⟨_, hc, rfl⟩ := ih
    exact ⟨_, .lam ok hc, rfl⟩
  | app _ _ l r =>
    obtain ⟨_, hf, rfl⟩ := l
    obtain ⟨_, hu, rfl⟩ := r
    exact ⟨_, .app hf hu, rfl⟩
  | @fold b g m ok h ih =>
    obtain ⟨_, hc, rfl⟩ := ih
    exact ⟨_, .call ⟨true,b,ok⟩ hc, rfl⟩
  | @unfold g m b h ih =>
    obtain ⟨_, hc, rfl⟩ := ih
    exact ⟨_, .call ⟨false,b,Q001Basis.resultValid h⟩ hc, rfl⟩

theorem eraseTyped (h : Typed g c a) : HasType g c.erase a := by
  induction h with
  | var atI ok => exact .var atI ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ hf hu => exact .app hf hu
  | call o _ ih =>
    obtain ⟨f,b,ok⟩ := o
    cases f
    · exact .unfold ih
    · exact .fold ok ih

/-- A slot below the current budget is still a bound variable. Higher slots
    have already received the closed identity. Original variables keep their indices. -/
def Client.fill (depth budget : Nat) (ix : Slot → Nat) : Client → Term
  | .var i => .var i
  | .lam b => .lam (b.fill (depth+1) budget ix)
  | .app f u => .app (f.fill depth budget ix) (u.fill depth budget ix)
  | .call o u => .app (if ix o < budget then .var (depth + ix o) else Term.identity)
      (u.fill depth budget ix)

private theorem fillOrdinary (h : Typed g c a) (lib : List Slot) (ix : Slot → Nat)
    (cover : ∀ o ∈ c.slots, lib[ix o]? = some o) :
    Ordinary (g ++ lib.map Slot.signature) (c.fill g.length lib.length ix) a := by
  induction h with
  | var atI ok =>
    have lt := (List.getElem?_eq_some_iff.mp atI).choose
    exact .var (by rw [List.getElem?_append_left lt]; exact atI) ok
  | lam ok _ ih => exact .lam ok (ih cover)
  | app _ _ left right =>
    exact .app (left fun o ho => cover o (List.mem_append_left _ ho))
      (right fun o ho => cover o (List.mem_append_right _ ho))
  | @call g u o _ ih =>
    have atI := cover o (by simp [Client.slots])
    have lt := (List.getElem?_eq_some_iff.mp atI).choose
    simp only [Client.fill, if_pos lt]
    apply Ordinary.app
    · apply Ordinary.var _ (slotValid o)
      simp [List.getElem?_append, atI]
    · exact ih fun s hs => cover s (List.mem_cons_of_mem o hs)

def nest : Nat → Term → Term
  | 0, m => m
  | n+1,m => .lam (nest n m)

private theorem nestCommute (n : Nat) (m : Term) : nest n (.lam m) = nest (n+1) m := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.lam ih

/-- Nearest binder first. The last element gives the outermost arrow. -/
def telescope : List Slot → Ty → Ty
  | [], a => a
  | o :: os, a => telescope os (.arr o.signature a)

private theorem abstractOrdinary (lib : List Slot) (h : Ordinary (lib.map Slot.signature) m a) :
    Ordinary [] (nest lib.length m) (telescope lib a) := by
  induction lib generalizing a m with
  | nil => exact h
  | cons o os ih =>
    rw [List.length_cons, ← nestCommute]
    exact ih (.lam (slotValid o) h)

def head (c : Client) (lib : List Slot) (ix : Slot → Nat) :=
  nest lib.length (c.fill 0 lib.length ix)

theorem headOrdinary (h : Typed [] c a) (cover : ∀ o ∈ c.slots, lib[ix o]? = some o) :
    Ordinary [] (head c lib ix) (telescope lib a) :=
  abstractOrdinary lib (fillOrdinary h lib ix cover)

private def removeAt : Nat → Nat → Term
  | 0, 0 => Term.identity
  | 0, i+1 => .var i
  | _+1, 0 => .var 0
  | k+1, i+1 => renameTerm Nat.succ (removeAt k i)

private theorem substLamRemove (k : Nat) (m : Term) :
    substTerm (removeAt k) (.lam m) = .lam (substTerm (removeAt (k+1)) m) := by
  simp only [substTerm, Term.lam.injEq]
  congr 1
  funext i
  cases i <;> rfl

private theorem removeLow (i k : Nat) (lt : i < k) : removeAt k i = .var i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simp [removeAt, ih i (by omega), renameTerm]

private theorem removeEq (k : Nat) : removeAt k k = Term.identity := by
  induction k with
  | zero => rfl
  | succ k ih => rw [removeAt, ih]; rfl

private theorem substNest (k n : Nat) (m : Term) :
    substTerm (removeAt k) (nest n m) = nest n (substTerm (removeAt (k+n)) m) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [nest, substLamRemove, ih, Nat.succ_add, Nat.add_succ]

private theorem fillStep (c : Client) (depth n : Nat) (ix : Slot → Nat)
    (scope : InScope depth c.erase) :
    substTerm (removeAt (depth+n)) (c.fill depth (n+1) ix) = c.fill depth n ix := by
  induction c generalizing depth with
  | var i =>
    change removeAt (depth+n) i = .var i
    change i < depth at scope
    exact removeLow _ _ (by omega)
  | lam c ih =>
    simp only [Client.fill, substLamRemove]
    rw [show depth+n+1 = (depth+1)+n by omega]
    exact congrArg Term.lam (ih (depth+1) scope)
  | app f u left right =>
    simp only [Client.fill, substTerm, left depth scope.1, right depth scope.2]
  | call o u ih =>
    simp only [Client.fill, substTerm, ih depth scope, Term.app.injEq, and_true]
    by_cases small : ix o < n
    · simp only [if_pos small, if_pos (show ix o < n+1 by omega), substTerm]
      exact removeLow _ _ (by omega)
    · by_cases eq : ix o = n
      · simp [eq, substTerm, removeEq]
      · rw [if_neg small, if_neg (show ¬ ix o < n+1 by omega)]
        rfl

private def stage (c : Client) (ix : Slot → Nat) (n : Nat) := nest n (c.fill 0 n ix)

private theorem stageStep (scope : InScope 0 c.erase) (ix : Slot → Nat) (n : Nat) :
    Beta (.app (stage c ix (n+1)) Term.identity) (stage c ix n) := by
  have h := substNest 0 n (c.fill 0 (n+1) ix)
  simp only [Nat.zero_add] at h
  have h' := fillStep c 0 n ix scope
  simp only [Nat.zero_add] at h'
  rw [h'] at h
  change Beta (.app (.lam (nest n _)) _) (nest n _)
  rw [← h]
  have root := Beta.root (b := nest n (c.fill 0 (n+1) ix)) (a := Term.identity)
  refine Eq.mp ?_ root
  congr 2
  funext i
  cases i <;> rfl

/-- Supply the same closed term λx.x at every argument position. -/
def feed : Nat → Term → Term
  | 0, m => m
  | n+1, m => .app (feed n m) Term.identity

private theorem feedStages (scope : InScope 0 c.erase) (ix : Slot → Nat) (k n : Nat) :
    Steps (feed k (stage c ix (n+k))) (stage c ix n) := by
  induction k generalizing n with
  | zero => exact .refl
  | succ k ih =>
    change Steps (.app (feed k (stage c ix (n+(k+1)))) Term.identity) _
    rw [show n+(k+1) = (n+1)+k by omega]
    exact appendSteps (leftSteps (ih (n+1))) (.next (stageStep scope ix n) .refl)

private theorem fillErase (c : Client) (depth : Nat) (ix : Slot → Nat) :
    Steps (c.fill depth 0 ix) c.erase := by
  induction c generalizing depth with
  | var => exact .refl
  | lam _ ih => exact lamSteps (ih (depth+1))
  | app _ _ left right => exact appSteps (left depth) (right depth)
  | call o _ ih =>
    simp only [Client.fill, Nat.not_lt_zero, if_false, Client.erase]
    exact .next Beta.root (ih depth)

/-- Filling markers with identities uses only scope, for arbitrary untyped clients. -/
theorem recoverScoped (scope : InScope 0 c.erase) (lib : List Slot) (ix : Slot → Nat) :
    Steps (feed lib.length (head c lib ix)) c.erase := by
  have s := feedStages scope ix lib.length 0
  simp only [Nat.zero_add] at s
  exact appendSteps s (fillErase c 0 ix)

theorem recoverSource (h : Typed [] c a) (lib : List Slot) (ix : Slot → Nat) :
    Steps (feed lib.length (head c lib ix)) c.erase :=
  recoverScoped (scopeOfPositive (eraseTyped h)) lib ix

theorem feedPositive (lib : List Slot) (h : HasType [] m (telescope lib a)) :
    HasType [] (feed lib.length m) a := by
  induction lib generalizing a with
  | nil => exact h
  | cons o os ih => exact .app (ih h) (identityAtSlot o)

private theorem firstFailure (lib : List Slot) (p : HasType [] m (telescope lib a))
    (good : Omega.Typable m) (bad : ¬Omega.Typable (feed lib.length m)) :
    ∃ n o z, n < lib.length ∧ o ∈ lib ∧ HasType [] (feed n m) (.arr o.signature z) ∧
      Omega.Typable (feed n m) ∧ ¬Omega.Typable (.app (feed n m) Term.identity) := by
  induction lib generalizing a with
  | nil => exact False.elim (bad good)
  | cons o os ih =>
    by_cases ok : Omega.Typable (feed os.length m)
    · exact ⟨os.length,o,a,by simp,by simp,feedPositive os p,ok,bad⟩
    · obtain ⟨n,s,z,lt,mem,typed,pre,next⟩ := ih (a := .arr o.signature a) p ok
      exact ⟨n,s,z,by simp; omega,List.mem_cons_of_mem o mem,typed,pre,next⟩

private theorem coversIndex {o : Slot} {lib : List Slot} (mem : o ∈ lib) : lib[lib.idxOf o]? = some (o : Slot) := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

/-- A separating application needs only one fixed right operand, even when
    the positive source uses many recursive types in both directions. -/
theorem identityBoundary (sr : SubjectReduction) : Target.Separation ↔
    ∃ h a n, ∃ (o : Slot) (z : Ty), Ordinary [] h a ∧ HasType [] (feed n h) (.arr o.signature z) ∧
      Omega.Typable (feed n h) ∧ ¬Omega.Typable (.app (feed n h) Term.identity) := by
  constructor
  · rintro ⟨m,⟨g,a,wf,hp⟩,no⟩
    obtain ⟨b,p⟩ := closePositive hp wf
    obtain ⟨c,hc,eq⟩ := extract p
    let lib := c.slots.eraseDups
    let ix := fun (o : Slot) => lib.idxOf o
    have hh := headOrdinary (lib := lib) (ix := ix) hc
      (fun _ mem => coversIndex (List.mem_eraseDups.mpr mem))
    have fail : ¬Omega.Typable (feed lib.length (head c lib ix)) := by
      intro typed
      exact no (openOfClosed (eq ▸ stepsKeep sr (recoverSource hc lib ix) typed))
    obtain ⟨n,o,z,_,_,hn,yes,last⟩ := firstFailure lib (Q002.toPositive (ordinaryUnfold hh))
      (Q002.unfoldOnlyTypable (ordinaryUnfold hh)) fail
    exact ⟨_,_,n,o,z,hh,hn,yes,last⟩
  · rintro ⟨h,_,n,o,_,_,positive,_,no⟩
    exact ⟨_, ⟨[],_,by simp,.app positive (identityAtSlot o)⟩,no⟩

/-- Both judgments testing the common domain start with empty contexts. -/
theorem identityDomain (sr : SubjectReduction) : Target.Separation ↔
    ∃ h a n, ∃ (o : Slot) (z : Ty), Ordinary [] h a ∧ HasType [] (feed n h) (.arr o.signature z) ∧
      Omega.Typable (feed n h) ∧ ¬∃ u v, Omega.HasType [] [] (feed n h) (.arr u v) ∧
        Omega.HasType [] [] Term.identity u := by
  rw [identityBoundary sr]
  constructor <;> rintro ⟨h,a,n,o,z,ha,hp,good,no⟩ <;> refine ⟨h,a,n,o,z,ha,hp,good,?_⟩
  · exact fun pair => no ((closedInterface (scopeOfPositive hp) (scopeOfPositive Positive.identityTyping)).mpr pair)
  · exact fun app => no ((closedInterface (scopeOfPositive hp) (scopeOfPositive Positive.identityTyping)).mp app)

/-- A client derivation may use either direction arbitrarily often, at this one body. -/
def OneBody (b : Ty) (c : Client) := ∀ o ∈ c.slots, o.body = b

def operation (b : Ty) (ok : valid (.mu b) = true) (fold : Bool) : Slot := ⟨fold,b,ok⟩

private def pairIx (first : Bool) (o : Slot) := if o.fold = first then 1 else 0

private theorem pairCover (only : OneBody b c) (ok : valid (.mu b) = true) (first : Bool) :
    ∀ s ∈ c.slots,
      [operation b ok (!first),operation b ok first][pairIx first s]? = some s := by
  intro s mem
  obtain ⟨f,d,v⟩ := s
  have eq : d = b := only _ mem
  subst d
  cases first <;> cases f <;> rfl

/-- Either order of the two identity arguments has a typable first application. -/
theorem firstIdentity (ok : valid (.mu b) = true) (first : Bool)
    (p : Ordinary [] h (.arr (operation b ok first).signature t)) :
    Omega.Typable (.app h Term.identity) := by
  cases first
  · apply Q002.unfoldOnlyTypable
    exact .app (ordinaryUnfold p) (.lam ok (.unfold (.var rfl ok)))
  · apply Q012.foldOnlyTypable
    have u := Q001Basis.unfoldValid ok
    exact .app (ordinaryFold p) (.lam u (.fold ok (.var rfl u)))

private def Client.pure : Term → Client
  | .var i => .var i
  | .lam m => .lam (Client.pure m)
  | .app f u => .app (Client.pure f) (Client.pure u)

private theorem pureErase (m : Term) : (Client.pure m).erase = m := by
  induction m <;> simp_all [Client.pure, Client.erase]

private theorem pureSlots (m : Term) : (Client.pure m).slots = [] := by
  induction m <;> simp_all [Client.pure, Client.slots]

private theorem pureTyped (h : Ordinary g m a) : Typed g (Client.pure m) a := by
  induction h with
  | var atI ok => exact .var atI ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ left right => exact .app left right

private def idClient (o : Slot) : Client := .lam (.call o (.var 0))

private theorem idClientTyped (o : Slot) : Typed g (idClient o) o.signature := by
  have v : valid o.input = true := (Bool.and_eq_true_iff.mp (slotValid o)).1
  exact .lam v (.call o (.var rfl v))

/-- The one-body separation question is exactly the two-identity test.
    The binder for each direction is shared even under arbitrary abstractions. -/
theorem oneBodyBoundary (sr : SubjectReduction) (b : Ty) (ok : valid (.mu b) = true)
    (first : Bool) :
    (∃ c a, Typed [] c a ∧ OneBody b c ∧ ¬Omega.Typable c.erase) ↔
    ∃ h a, Ordinary [] h (.arr (operation b ok first).signature
      (.arr (operation b ok (!first)).signature a)) ∧
      Omega.Typable (.app h Term.identity) ∧ ¬Omega.Typable (feed 2 h) := by
  constructor
  · rintro ⟨c,a,p,only,bad⟩
    let lib := [operation b ok (!first),operation b ok first]
    have hp := headOrdinary p (pairCover only ok first)
    refine ⟨head c lib (pairIx first),a,hp,firstIdentity ok first hp,?_⟩
    exact fun t => bad (stepsKeep sr (recoverSource p lib (pairIx first)) t)
  · rintro ⟨h,a,p,_,bad⟩
    let f := operation b ok first
    let s := operation b ok (!first)
    let c := Client.app (.app (Client.pure h) (idClient f)) (idClient s)
    refine ⟨c,a,.app (.app (pureTyped p) (idClientTyped f)) (idClientTyped s),?_,?_⟩
    · intro o mem
      simp [c, Client.slots, pureSlots, idClient] at mem
      rcases mem with rfl | rfl <;> rfl
    · simpa only [c, Client.erase, idClient, pureErase, Term.identity, feed] using bad

private def Stable (fold : Bool) (m : Term) (a : Ty) :=
  if fold then Q012.FoldOnly [] m a else Q002.UnfoldOnly [] m a

private theorem stableHead (p : Ordinary [] h a) (f : Bool) : Stable f h a := by
  cases f
  · exact ordinaryUnfold p
  · exact ordinaryFold p

private theorem stableApply (o : Slot) (p : Stable o.fold m (.arr o.signature a)) :
    Stable o.fold (.app m Term.identity) a := by
  obtain ⟨f,b,ok⟩ := o
  cases f
  · exact Q002.UnfoldOnly.app p (.lam ok (.unfold (.var rfl ok)))
  · have u := Q001Basis.unfoldValid ok
    exact Q012.FoldOnly.app p (.lam u (.fold ok (.var rfl u)))

private theorem feedStable (lib : List Slot) (same : ∀ o ∈ lib, o.fold = f)
    (p : Stable f m (telescope lib a)) : Stable f (feed lib.length m) a := by
  induction lib generalizing a with
  | nil => exact p
  | cons o os ih =>
    have eq := same o (List.mem_cons_self ..)
    have prefixTyped := ih (fun s hs => same s (List.mem_cons_of_mem o hs)) p
    rw [← eq] at prefixTyped ⊢
    exact stableApply o prefixTyped

private theorem stableOmega (p : Stable f m a) : Omega.Typable m := by
  cases f
  · exact Q002.unfoldOnlyTypable p
  · exact Q012.foldOnlyTypable p

private theorem telescopeAppend (x y : List Slot) (a : Ty) :
    telescope (x ++ y) a = telescope y (telescope x a) := by
  induction x generalizing a with
  | nil => rfl
  | cons o os ih => exact ih (.arr o.signature a)

private theorem feedMore (n k : Nat) (m : Term) : feed (n+k) m = feed k (feed n m) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun f => Term.app f Term.identity) ih

/-- All slots of one direction can be supplied first. Consequently the failed
    identity may be chosen to have either requested source direction. -/
theorem directionalBoundary (sr : SubjectReduction) (dir : Bool) : Target.Separation ↔
    ∃ h a n, ∃ (o : Slot) (z : Ty), o.fold = dir ∧ Ordinary [] h a ∧
      HasType [] (feed n h) (.arr o.signature z) ∧ Omega.Typable (feed n h) ∧
        ¬Omega.Typable (.app (feed n h) Term.identity) := by
  constructor
  · rintro ⟨m,⟨g,a,wf,hp⟩,no⟩
    obtain ⟨b,p⟩ := closePositive hp wf
    obtain ⟨c,hc,eq⟩ := extract p
    let allSlots := c.slots.eraseDups
    let lastSlots := allSlots.filter fun o => o.fold == dir
    let early := allSlots.filter fun o => o.fold != dir
    let lib := lastSlots ++ early
    let ix := fun (o : Slot) => lib.idxOf o
    have cover : ∀ o ∈ c.slots, lib[ix o]? = some o := by
      intro o mem
      apply coversIndex
      have hm : o ∈ allSlots := List.mem_eraseDups.mpr mem
      by_cases hd : o.fold = dir <;> simp [lib, lastSlots, early, hm, hd]
    have hh := headOrdinary hc cover
    have shaped : Ordinary [] (head c lib ix) (telescope early (telescope lastSlots b)) := by
      simpa only [lib, telescopeAppend] using hh
    have uniform : ∀ o ∈ early, o.fold = !dir := by
      intro o mem
      have neq : o.fold ≠ dir := by simpa using (List.mem_filter.mp mem).2
      cases dir <;> cases h : o.fold <;> simp_all
    have begin := stableOmega (feedStable early uniform (stableHead shaped (!dir)))
    have partialP := feedPositive early (Q002.toPositive (ordinaryUnfold shaped))
    have joined : ∀ k, feed k (feed early.length (head c lib ix)) =
        feed (early.length+k) (head c lib ix) := fun k => (feedMore _ k _).symm
    have fail : ¬Omega.Typable (feed lastSlots.length (feed early.length (head c lib ix))) := by
      rw [joined, Nat.add_comm, ← List.length_append]
      exact fun t => no (openOfClosed (eq ▸ stepsKeep sr (recoverSource hc lib ix) t))
    obtain ⟨n,o,z,_,mem,hn,yes,last⟩ := firstFailure lastSlots partialP begin fail
    rw [joined] at hn yes last
    exact ⟨_,_,_,o,z,beq_iff_eq.mp (List.mem_filter.mp mem).2,hh,hn,yes,last⟩
  · rintro ⟨h,_,n,o,_,_,_,positive,_,no⟩
    exact ⟨_,⟨[],_,by simp,.app positive (identityAtSlot o)⟩,no⟩

end Problem5.Work.Q016Identity
