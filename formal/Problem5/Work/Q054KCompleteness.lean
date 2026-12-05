import Problem5.Work.Q050CycleConsumer
import Problem5.Work.Q031FixedObserver
import Problem5.Work.Q043ConsumerSets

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

private theorem stepsAt (red : Steps m v) (ok : Q015Reduction.Good d g) (ht : HasType d g m t) :
    HasType d g v t := by
  induction red with
  | refl => exact ht
  | next st _ ih => exact ih (Q015Reduction.subjectReduction ht ok st)

/-- Exact result at every fixed kind context and well-kinded term environment. -/
theorem fixedInput (sc : InScope 0 h) (ok : Q015Reduction.Good d g) :
    HasType d g (operator n h) (.arr selector t) ↔ HasType d g (feed n h) t := by
  constructor
  · intro op
    exact stepsAt (recovers sc) ok (.app op kSelector)
  · intro body
    apply HasType.lam sk
    rw [feedExtra]
    exact replay (restrictTerm (g' := selector :: g) body (feedScope sc n) (by omega)) rfl rfl

theorem sameResult (sc : InScope 0 h) (ok : Q015Reduction.Good d g) :
    HasType d g (.app (operator n h) Term.kestrel) t ↔ HasType d g (feed n h) t :=
  ⟨stepsAt (recovers sc) ok,fun ht => .app ((fixedInput sc ok).mpr ht) kSelector⟩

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

/-- All markers in this filling are bound variables. A guarded application
    has a variable-headed function, including when its old head was a lambda. -/
private theorem filledNormal (hg : Q029NormalSpine.Guarded c)
    (covers : ∀ o ∈ c.slots, ix o < n) : Q029NormalSpine.Normal (c.fill depth n ix) := by
  induction hg generalizing depth with
  | var => trivial
  | lam _ ih => exact ih covers
  | @app f u slot _ _ hf hu =>
    have atSlot := covers slot (by simp [Client.slots])
    simp only [Client.fill,if_pos atSlot,Q029NormalSpine.Normal]
    exact ⟨⟨trivial,hf (fun o mem => covers o (by simp [Client.slots,mem])),by intro _ eq; cases eq⟩,
      hu (fun o mem => covers o (by simp [Client.slots,mem])),by intro _ eq; cases eq⟩
  | @call o u _ ih =>
    have atSlot := covers o (by simp [Client.slots])
    simp only [Client.fill,if_pos atSlot,Q029NormalSpine.Normal]
    exact ⟨trivial,ih (fun a mem => covers a (by simp [Client.slots,mem])),by intro _ eq; cases eq⟩

/-- For each individual source derivation recover its very subject, after
    abstracting its original term context. The result does not assume separation. -/
theorem represent (hp : Positive.HasType g m a) (valid : ∀ t ∈ g, Positive.valid t = true) :
    ∃ (lib : List Slot) (s : Positive.Ty) (h : Term),
      InScope 0 h ∧ Ordinary [] h (telescope lib s) ∧ Normal h ∧
      Steps (.app (operator lib.length h) Term.kestrel) (closeTerm g.length m) := by
  obtain ⟨s,closed⟩ := closePositive hp valid
  obtain ⟨c,hc,original⟩ := extract closed
  obtain ⟨v,hv,erase,guard⟩ := Q029NormalSpine.protect hc
  let lib := v.slots.eraseDups
  let ix := lib.idxOf
  have cover (o : Slot) (ho : o ∈ v.slots) : lib[ix o]? = some o := by
    have lt := List.idxOf_lt_length_iff.mpr (show o ∈ lib from List.mem_eraseDups.mpr ho)
    rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  have ord := headOrdinary hv cover
  have sc := scopeOfPositive (Q002.toPositive (ordinaryUnfold ord))
  have hn := filledNormal (depth := 0) guard (fun o mem => (List.getElem?_eq_some_iff.mp (cover o mem)).choose)
  exact ⟨lib,s,head v lib ix,sc,ord,normalNest _ hn,
    appendSteps (recovers sc) (by simpa only [erase,original] using recoverSource hv lib ix)⟩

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
    obtain ⟨m,⟨g,t,valid,source⟩,outside⟩ := sep
    obtain ⟨lib,a,h,sc,hh,hn,red⟩ := represent source valid
    have pos := sourceApplication hh
    exact ⟨lib,a,h,_,sc,hh,Q031FixedObserver.clientNormal hn,
      Q031FixedObserver.simplyTypedOfOrdinary (Q031FixedObserver.clientOrdinary hh _),
      Q031FixedObserver.usedOnce sc,pos.1,pos.2.2,
      fun hK => outside (openOfClosed (stepsKeep Q015Reduction.typableSubjectReduction red hK))⟩
  · rintro ⟨lib,a,h,_,_,_,_,_,_,_,pos,bad⟩
    exact ⟨_,⟨[],a,by simp,pos⟩,bad⟩

namespace FixedStream
open Q043ConsumerSets (Proper SystemF)

private abbrev o := Positive.Ty.var 0
private abbrev R := Q049KCycle.stream
private abbrev endR := Positive.Ty.arr R R
private abbrev outR := Positive.Ty.arr o R

/-- A finite head unfolding to an atom or arrow. Children of the arrow stay literal. -/
private inductive View : Positive.Ty → Positive.Ty → Prop where
  | atom : View (.var i) (.var i)
  | arr : View (.arr a b) (.arr a b)
  | mu : View (Positive.unfoldBody t) a → View (.mu t) a

private theorem uniqueView (h : View t a) (j : View t b) : a = b := by
  induction h generalizing b with
  | atom | arr => cases j; rfl
  | mu _ ih => cases j with | mu v => exact ih v

private theorem streamView : View R outR := .mu .arr

private theorem bodyAt (h : Positive.HasType g m t) (eq : m = .lam b) (view : View t (.arr a c)) :
    Positive.HasType (a :: g) b c := by
  induction h with
  | var | app => cases eq
  | lam _ hb _ => cases eq; cases view; exact hb
  | fold _ _ ih => cases view with | mu inner => exact ih eq inner
  | unfold _ ih => exact ih eq (.mu view)

private abbrev B := Q025UniversalDomains.bottom
/-- A fixed domain for K on the stream-restricted clients. -/
def streamSelector := Ty.all .star (.arr (.var 0) (.arr B (.var 0)))
private theorem pb : Proper d B := .all (.var rfl)
private theorem ps : Proper d streamSelector := .all (.arr (.var rfl) (.arr pb (.var rfl)))

private def tower : Nat → Ty
  | 0 => B
  | n+1 => .arr B (tower n)

private theorem pt (n : Nat) : Proper d (tower n) := by
  induction n with
  | zero => exact pb
  | succ n ih => exact .arr pb ih

private def Flexible (g : List Ty) (m : Term) := ∀ t, Proper [] t → SystemF [] g m t
private def Cofinal (g : List Ty) (m : Term) := ∀ n, ∃ j, n ≤ j ∧ SystemF [] g m (tower j)
private def Typed (g : List Ty) (m : Term) := ∃ t, Proper [] t ∧ SystemF [] g m t

private inductive Role where
  | lam | other | mark | tail

private def nextRole : Role → Role
  | .mark | .tail => .tail
  | .lam | .other => .other

private def role (i : Nat) : Term → Role
  | .var j => if j = i then .mark else .other
  | .lam _ => .lam
  | .app f _ => nextRole (role i f)

private def Info (g : List Ty) (m : Term) (t : Positive.Ty) : Role → Prop
  | .lam => (∃ a b, View t (.arr a b)) ∧ Typed g m ∧ (View t outR → Cofinal g m)
  | .other => Flexible g m
  | .mark => View t endR ∧ SystemF [] g m streamSelector
  | .tail => View t outR ∧ Cofinal g m

private theorem transportInfo {r : Role} (h : Info g m t r) (eq : ∀ z, View t z ↔ View u z) :
    Info g m u r := by
  cases r with
  | other => exact h
  | mark | tail => exact ⟨(eq _).mp h.1,h.2⟩
  | lam =>
    obtain ⟨⟨a,b,v⟩,ht,cof⟩ := h
    exact ⟨⟨a,b,(eq _).mp v⟩,ht,fun v => cof ((eq _).mpr v)⟩

private theorem someType {r : Role} (h : Info g m t r) : Typed g m := by
  cases r with
  | other => exact ⟨B,pb,h _ pb⟩
  | lam => exact h.2.1
  | mark => exact ⟨_,ps,h.2⟩
  | tail => obtain ⟨j,_,p⟩ := h.2 0; exact ⟨_,pt j,p⟩

private theorem atAtom {r : Role} (h : Info g m t r) (v : View t o) : Flexible g m := by
  cases r with
  | other => exact h
  | lam => obtain ⟨_,_,a⟩ := h.1; cases uniqueView v a
  | mark | tail => cases uniqueView v h.1

private theorem atStream {r : Role} (h : Info g m t r) (v : View t outR) : Cofinal g m := by
  cases r with
  | lam => exact h.2.2 v
  | other => exact fun n => ⟨n,Nat.le_refl _,h _ (pt n)⟩
  | mark => cases uniqueView v h.1
  | tail => exact h.2

private def Env (i : Nat) (s : List Positive.Ty) (g : List Ty) :=
  s[i]? = some endR ∧ g[i]? = some streamSelector ∧
  ∀ (j : Nat) a, j ≠ i → s[j]? = some a → g[j]? = some B

private theorem more (env : Env i s g) : Env (i+1) (a :: s) (B :: g) := by
  refine ⟨env.1,env.2.1,?_⟩
  intro j t ne loc
  cases j with
  | zero => rfl
  | succ j => exact env.2.2 j t (by omega) loc

private theorem lambdaRole (e : role i m = .lam) : ∃ b, m = .lam b := by
  cases m with
  | var j => simp only [role] at e; split at e <;> contradiction
  | lam b => exact ⟨_,rfl⟩
  | app f u => cases val : role i f <;> simp [role,val,nextRole] at e

/-- The distinguished declaration is an endomorphism on the fixed stream.
    No bound on the number of its occurrences is needed. -/
private theorem interpret (ht : Positive.HasType s m t) (hn : Q029NormalSpine.Normal m)
    (env : Env i s g) : Info g m t (role i m) := by
  induction ht generalizing i g with
  | @var sg j a loc _ =>
    by_cases same : j = i
    · subst j
      have e := Option.some.inj (loc.symm.trans env.1)
      subst a
      simpa [role] using
        (show Info g (.var i) endR .mark from ⟨.arr,.var env.2.1 ps⟩)
    · have bottom : SystemF [] g (.var j) B := .var (env.2.2 _ _ same loc) pb
      simpa [role,same,Info] using (show Flexible g (.var j) from fun _ p => .inst bottom p)
  | @lam a s b c _ _ ih =>
    have hb := ih hn (more (a := a) env)
    obtain ⟨ty,pk,hbody⟩ := someType hb
    refine ⟨⟨a,c,.arr⟩,⟨_,.arr pb pk,.lam pb hbody⟩,?_⟩
    intro view n
    cases view
    obtain ⟨j,lower,body⟩ := atStream hb streamView n
    exact ⟨j+1,by omega,.lam pb body⟩
  | @app s f a c u _ _ ihf ihu =>
    have hf := ihf hn.1 env
    have hu := ihu hn.2.1 env
    change Info g (.app f u) c (nextRole (role i f))
    cases tag : role i f with
    | lam =>
      obtain ⟨b,eq⟩ := lambdaRole tag
      exact False.elim (hn.2.2 b eq)
    | other =>
      rw [tag] at hf
      obtain ⟨ty,p,typed⟩ := someType hu
      exact fun t kt => SystemF.app (hf _ (.arr p kt)) typed
    | mark =>
      rw [tag] at hf
      obtain ⟨view,mark⟩ := hf
      cases view
      refine ⟨streamView,?_⟩
      intro n
      obtain ⟨j,lower,arg⟩ := atStream hu streamView n
      have op : SystemF [] g f (.arr (tower j) (.arr B (tower j))) := .inst mark (pt j)
      exact ⟨j+1,by omega,.app op arg⟩
    | tail =>
      rw [tag] at hf
      obtain ⟨view,wide⟩ := hf
      cases view
      refine ⟨streamView,?_⟩
      intro n
      obtain ⟨j,lower,op⟩ := wide (n+1)
      cases j with
      | zero => omega
      | succ j => exact ⟨j,by omega,.app op (atAtom hu .atom _ pb)⟩
  | fold _ _ ih => exact transportInfo (ih hn env) (fun _ => ⟨View.mu,fun | .mu v => v⟩)
  | unfold _ ih => exact transportInfo (ih hn env) (fun _ => ⟨fun | .mu v => v, View.mu⟩)

theorem normalApplication (hn : Q029NormalSpine.Normal b)
    (hp : Positive.HasType [] (.lam b) (.arr endR a)) :
    ∃ t, Proper [] t ∧ SystemF [] [] (.lam b) (.arr streamSelector t) ∧
      SystemF [] [] (.app (.lam b) Term.kestrel) t := by
  have env : Env 0 [endR] [streamSelector] := ⟨rfl,rfl,by intro j t ne loc; cases j <;> simp_all⟩
  obtain ⟨t,p,body⟩ := someType (interpret (bodyAt hp rfl .arr) hn env)
  have op := SystemF.lam ps body
  have k : SystemF [] [] Term.kestrel streamSelector :=
    .gen (.lam (.var rfl) (.lam pb (.var rfl (.var rfl))))
  exact ⟨t,p,op,.app op k⟩

private theorem closedNormalLam (m : Term) (sc : InScope 0 m) (hn : Q029NormalSpine.Normal m) :
    ∃ b, m = .lam b := by
  induction m with
  | var => exact False.elim (Nat.not_lt_zero _ sc)
  | lam b => exact ⟨b,rfl⟩
  | app _ _ hf _ =>
    obtain ⟨b,eq⟩ := hf sc.1 hn.1
    exact False.elim (hn.2.2 b eq)

/-- All closed normal operators positively accepting the stream endomorphism
    admit the same System F selector input, with any number of uses. -/
theorem normalClient (hn : Q029NormalSpine.Normal h) (hp : Positive.HasType [] h (.arr endR a)) :
    ∃ t, Proper [] t ∧ SystemF [] [] h (.arr streamSelector t) ∧
      SystemF [] [] (.app h Term.kestrel) t := by
  obtain ⟨b,rfl⟩ := closedNormalLam h (scopeOfPositive hp) hn
  exact normalApplication hn hp

theorem normalEscapes (hn : Q029NormalSpine.Normal h) (hp : Positive.HasType [] h (.arr endR a)) :
    ¬ Q050CycleConsumer.ForcesCycle h := by
  obtain ⟨_,_,op,_⟩ := normalClient hn hp
  have k : HasType [] [] Term.kestrel streamSelector :=
    .gen (.lam (.var rfl) (.lam (Q043ConsumerSets.kindOf pb) (.var rfl (.var rfl))))
  exact fun all => Q050CycleConsumer.rejectsK (all _ _ (Q043ConsumerSets.embed op)) k

/-- Recover application premises through head fold/unfold. The result keeps
    exactly the finite head views of the application's original codomain. -/
private theorem appAt (h : Positive.HasType g m t) (eq : m = .app f u) :
    ∃ a b, Positive.HasType g f (.arr a b) ∧ Positive.HasType g u a ∧
      ∀ z, View b z ↔ View t z := by
  induction h with
  | var | lam => cases eq
  | app hf hu _ _ => cases eq; exact ⟨_,_,hf,hu,fun _ => Iff.rfl⟩
  | fold _ _ ih =>
    obtain ⟨a,b,f,u,views⟩ := ih eq
    exact ⟨a,b,f,u,fun z => (views z).trans ⟨View.mu,fun | .mu v => v⟩⟩
  | unfold _ ih =>
    obtain ⟨a,b,f,u,views⟩ := ih eq
    exact ⟨a,b,f,u,fun z => (views z).trans ⟨fun | .mu v => v,View.mu⟩⟩

private theorem varAt (h : Positive.HasType g m t) (eq : m = .var i)
    (slot : g[i]? = some a) (view : View a z) : View t z := by
  induction h with
  | var loc _ => cases eq; cases loc.symm.trans slot; exact view
  | app | lam => cases eq
  | fold _ _ ih => exact .mu (ih eq slot)
  | unfold _ ih => cases ih eq slot with | mu v => exact v

private theorem noAtomLam (h : Positive.HasType g m t) (eq : m = .lam b) (v : View t o) : False := by
  induction h with
  | var | app => cases eq
  | lam => cases v
  | fold _ _ ih => cases v with | mu u => exact ih eq u
  | unfold _ ih => exact ih eq (.mu v)

/-- Even a passing instance of the literal template cannot receive this fixed
    source input: the first literal I after k h would have to inhabit atom o. -/
theorem templateRejected : ¬Positive.HasType g (operator n h) (.arr endR a) := by
  intro op
  have body := bodyAt op rfl .arr
  change Positive.HasType (endR :: g) (feed (n+1) (.app (.var 0) h)) a at body
  rw [feedExtra n] at body
  have peel {f t} (k : Nat) (ht : Positive.HasType (endR :: g) (feed k f) t) :
      ∃ v, Positive.HasType (endR :: g) f v := by
    induction k generalizing t with
    | zero => exact ⟨_,ht⟩
    | succ j ih =>
      obtain ⟨_,_,left,_,_⟩ := appAt ht rfl
      exact ih left
  obtain ⟨_,both⟩ := peel n body
  obtain ⟨_,_,fn,ident,_⟩ := appAt both rfl
  obtain ⟨_,_,k,_,views⟩ := appAt fn rfl
  have vk := varAt k rfl (show (endR :: g)[0]? = some endR from rfl) View.arr
  cases vk
  cases (views _).mp streamView
  exact noAtomLam ident rfl .atom

/-- The numeral two uses k twice. Its positive stream derivation gives a
    System F derivation for the literal 2 K without any one-use premise. -/
theorem twiceControl : ∃ t, SystemF [] [] (.app Term.two Term.kestrel) t := by
  have hn : Q029NormalSpine.Normal Term.two := by
    simp [Term.two,Q029NormalSpine.Normal]
  have pos : Positive.HasType [] Term.two (.arr endR endR) :=
    .lam rfl (.lam rfl (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl))))
  obtain ⟨t,_,_,typed⟩ := normalClient hn pos
  exact ⟨t,typed⟩

end FixedStream
/-- Controls for the target transfer. The bad head is Q031's normal closed
    head whose two-identity feed reduces to W W. No positive typing is assumed for it. -/
theorem controls :
    HasType [] [] (.app (operator 0 Term.identity) Term.kestrel) P ∧
    ¬Omega.Typable (.app (operator 2 Q031FixedObserver.badHead) Term.kestrel) := by
  have good : Q015Reduction.Good [] [] := by intro i t e; simp at e
  have scId : InScope 0 Term.identity := by change 0 < 1; decide
  refine ⟨(sameResult scId good).mpr Omega.polymorphicIdentity,?_⟩
  have sc := scopeOfPositive (Q002.toPositive (ordinaryUnfold Q031FixedObserver.badHeadOrdinary))
  intro typed
  exact Q028PrefixObstruction.pairUntypable (stepsKeep Q015Reduction.typableSubjectReduction
    (appendSteps (recovers sc) Q031FixedObserver.badFeed) typed)

end Problem5.Work.Q054KCompleteness
