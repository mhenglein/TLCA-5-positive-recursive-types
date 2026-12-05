import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q049KCycle
import Problem5.Work.Q050CycleConsumer
import Problem5.Work.Q029NormalSpine

namespace Problem5.Work.Q058StreamLet

open Omega
open Q043ConsumerSets (Proper SystemF)
open Q049KCycle

private abbrev o : Positive.Ty := .var 0
private abbrev R : Positive.Ty := Q049KCycle.stream
private abbrev endR : Positive.Ty := .arr R R
private abbrev outR : Positive.Ty := .arr o R
private abbrev B : Ty := Q025UniversalDomains.bottom

/-! Finite source head views.  A fold or unfold only changes how many `mu`
    constructors must be crossed before reaching the first atom or arrow. -/
private inductive View : Positive.Ty → Positive.Ty → Prop where
  | atom : View (.var i) (.var i)
  | arr : View (.arr a b) (.arr a b)
  | mu : View (Positive.unfoldBody t) a → View (.mu t) a

private theorem uniqueView (h : View t a) (j : View t b) : a = b := by
  induction h generalizing b with
  | atom | arr => cases j; rfl
  | mu _ ih => cases j with | mu v => exact ih v

private theorem streamView : View R outR := by
  apply View.mu
  exact .arr

private def tower (terminal : Ty) : Nat → Ty
  | 0 => terminal
  | n+1 => .arr B (tower terminal n)

private theorem bottomRename (r : Nat → Nat) : B.rename r = B := by
  simp [B, Q025UniversalDomains.bottom, Ty.rename, upRen]

private theorem towerVarRename (n : Nat) :
    (tower (.var 0) n).rename (upRen Nat.succ) = tower (.var 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, Ty.rename, bottomRename, ih]

private theorem towerProper (terminal : Ty) (p : Proper d terminal) (n : Nat) :
    Proper d (tower terminal n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact .arr (.all (.var rfl)) ih

private theorem bottomProper : Proper d B := .all (.var rfl)

/-! A marked stream producer receives one package whose arity is chosen by the
    syntax bound.  The parameter `q` means `q+1` leading B arguments. -/
private def package (q : Nat) : Ty := .all .star (tower (.var 0) (q+1))

private theorem packageProper (q : Nat) : Proper d (package q) := by
  apply Proper.all
  exact towerProper (.var 0) (.var rfl) (q+1)

private theorem packageRename (q : Nat) : (package q).rename Nat.succ = package q := by
  simp [package, Ty.rename, towerVarRename]

private abbrev selector : Ty := .all .star (.arr (.var 0) (.arr B (.var 0)))
private theorem selectorProper : Proper d selector :=
  .all (.arr (.var rfl) (.arr (.all (.var rfl)) (.var rfl)))

private theorem selectorRename : selector.rename Nat.succ = selector := by
  simp [selector, Ty.rename, upRen, bottomRename]

private theorem towerAdd (terminal : Ty) (m n : Nat) :
    tower (tower terminal m) n = tower terminal (n + m) := by
  induction n with
  | zero => simp [tower]
  | succ n ih => simp [tower, ih, Nat.succ_add]

private def instSub (z : Ty) : Nat → Ty
  | 0 => z
  | n+1 => .var n

private theorem bottomSub (z : Ty) : B.subst (instSub z) = B := by
  simp [B, Q025UniversalDomains.bottom, Ty.subst, liftSub]

private theorem towerSub (z : Ty) (n : Nat) :
    (tower (.var 0) n).subst (instSub z) = tower z n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, Ty.subst, bottomSub, ih]

private theorem packageInst (q : Nat) (z : Ty) :
    Omega.instantiate (tower (.var 0) (q+1)) z = tower z (q+1) := by
  change (tower (.var 0) (q+1)).subst (instSub z) = tower z (q+1)
  exact towerSub z (q+1)

private theorem noAtomLam (h : Positive.HasType g m t) (eq : m = .lam b)
    (view : View t o) : False := by
  induction h with
  | var | app => cases eq
  | lam => cases view
  | fold _ _ ih => cases view with | mu u => exact ih eq u
  | unfold _ ih => exact ih eq (.mu view)

private theorem atBody (h : Positive.HasType g m t) (eq : m = .lam b)
    (view : View t (.arr a c)) : Positive.HasType (a :: g) b c := by
  induction h with
  | var | app => cases eq
  | lam _ hb _ => cases eq; cases view; exact hb
  | fold _ _ ih => cases view with | mu inner => exact ih eq inner
  | unfold _ ih => exact ih eq (.mu view)

/-! The target context has two distinguished source variables.  `x` has
    source type `R` and receives the package `∀T.B^(q+1)→T`; `k` has source
    type `R→R` and receives the K-compatible selector.  Other declarations
    receive `B`.  The x slot may be absent while we interpret the producer u.
 -/
private def Env (q x k : Nat) (s : List Positive.Ty) (g : List Ty) : Prop :=
  s[k]? = some endR ∧ g[k]? = some selector ∧
  ((s[x]? = some R ∧ g[x]? = some (package q)) ∨
    (s[x]? = none ∧ g[x]? = none)) ∧
  ∀ (j : Nat) a, j ≠ x → j ≠ k → s[j]? = some a → g[j]? = some B

private theorem more (env : Env q x k s g) :
    Env q (x+1) (k+1) (a :: s) (B :: g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using env.1
  · simpa using env.2.1
  · cases env.2.2.1 with
    | inl h => left; exact ⟨by simpa using h.1, by simpa using h.2⟩
    | inr h => right; exact ⟨by simpa using h.1, by simpa using h.2⟩
  · intro j t jx jk loc
    cases j with
    | zero => rfl
    | succ j =>
      apply env.2.2.2 j t
      · intro eq; apply jx; simp [eq]
      · intro eq; apply jk; simp [eq]
      · exact loc

private def bound (q x k : Nat) : Term → Nat
  | .var j => if j = x then q+1 else 0
  | .lam b => bound q (x+1) (k+1) b + 1
  | .app f u => bound q x k f + bound q x k u + 1

private def nodes : Term → Nat
  | .var _ => 1
  | .lam b => nodes b + 1
  | .app f u => nodes f + nodes u + 1

private theorem boundLeNodes (scope : Q001Basis.InScope n m) (fresh : n ≤ x) :
    bound q x k m ≤ nodes m := by
  induction m generalizing n x k with
  | var j =>
    have ne : j ≠ x := by
      intro eq
      have : j < n := scope
      subst j
      omega
    simp [bound, ne, nodes]
  | lam b ih =>
    simp only [bound, nodes] at *
    apply Nat.add_le_add_right
    exact ih (n := n+1) (x := x+1) (k := k+1) scope (by omega)
  | app f u ihf ihu =>
    simp only [bound, nodes] at *
    have hf := ihf (k := k) scope.1 fresh
    have hu := ihu (k := k) scope.2 fresh
    omega

private abbrev Flexible (d : List Kind) (g : List Ty) (m : Term) :=
  ∀ t, Proper d t → SystemF d g m t

private abbrev Cofinal (q x k : Nat) (d : List Kind) (g : List Ty) (m : Term) :=
  ∀ n, bound q x k m ≤ n → ∀ t, Proper d t →
    SystemF d g m (tower t n)

private abbrev Typed (d : List Kind) (g : List Ty) (m : Term) :=
  ∃ t, Proper d t ∧ SystemF d g m t

private inductive Role where
  | lam
  | other
  | xmark
  | kmark
  | tail

private def nextRole : Role → Role
  | .xmark | .kmark | .tail => .tail
  | .lam | .other => .other

private def role (x k : Nat) : Term → Role
  | .var j => if j = x then .xmark else if j = k then .kmark else .other
  | .lam _ => .lam
  | .app f _ => nextRole (role x k f)

private def Info (q x k : Nat) (d : List Kind) (g : List Ty)
    (m : Term) (t : Positive.Ty) : Role → Prop
  | .lam =>
      (∃ a b, View t (.arr a b)) ∧ Typed d g m ∧
        (View t outR → Cofinal q x k d g m)
  | .other => Flexible d g m
  | .xmark => m = .var x ∧ View t outR ∧ SystemF d g m (package q)
  | .kmark => View t endR ∧ SystemF d g m selector
  | .tail => View t outR ∧ Cofinal q x k d g m

private theorem transportInfo {r : Role} (h : Info q x k d g m t r)
    (eq : ∀ z, View t z ↔ View u z) : Info q x k d g m u r := by
  cases r with
  | other => exact h
  | xmark => exact ⟨h.1, (eq _).mp h.2.1, h.2.2⟩
  | kmark | tail => exact ⟨(eq _).mp h.1, h.2⟩
  | lam =>
    obtain ⟨⟨a,b,v⟩,ht,cof⟩ := h
    exact ⟨⟨a,b,(eq _).mp v⟩,ht,fun v => cof ((eq _).mpr v)⟩

private theorem someType (h : Info q x k d g m t r) : Typed d g m := by
  cases r with
  | other => exact ⟨B,.all (.var rfl),h _ (.all (.var rfl))⟩
  | lam => exact h.2.1
  | xmark => exact ⟨package q,packageProper q,h.2.2⟩
  | kmark => exact ⟨selector,selectorProper,h.2⟩
  | tail => exact ⟨tower B (bound q x k m),
      towerProper B (.all (.var rfl)) _,h.2 _ (Nat.le_refl _) _ (.all (.var rfl))⟩

private theorem atAtom {r : Role} (h : Info q x k d g m t r)
    (v : View t o) : Flexible d g m := by
  cases r with
  | other => exact h
  | lam => obtain ⟨_,_,a⟩ := h.1; cases uniqueView v a
  | xmark => obtain ⟨_,v',_⟩ := h; cases uniqueView v v'
  | kmark => obtain ⟨v',_⟩ := h; cases uniqueView v v'
  | tail => obtain ⟨v',_⟩ := h; cases uniqueView v v'

private theorem atStream {r : Role} (h : Info q x k d g m t r)
    (v : View t outR) : Cofinal q x k d g m := by
  cases r with
  | lam => exact h.2.2 v
  | other =>
    exact fun n _ z pz => h _ (towerProper z pz n)
  | xmark =>
    rcases h with ⟨rfl,viewX,mark⟩
    intro n hn z pz
    simp [bound] at hn
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    have typed := SystemF.inst mark (towerProper z pz r)
    rw [packageInst] at typed
    simpa [towerAdd, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using typed
  | kmark =>
    obtain ⟨v',_⟩ := h
    cases uniqueView v v'
  | tail => exact h.2

private theorem lambdaRole (e : role x k m = .lam) : ∃ b, m = .lam b := by
  cases m with
  | var j =>
    by_cases h₁ : j = x
    · simp [role,h₁] at e
    · by_cases h₂ : j = k
      · subst j
        simp [role,h₁] at e
      · simp [role,h₁,h₂] at e
  | lam b => exact ⟨_,rfl⟩
  | app f u => cases val : role x k f <;> simp [role,val,nextRole] at e

private theorem interpret (ht : Positive.HasType s m t)
    (hn : Q029NormalSpine.Normal m) (env : Env q x k s g) (neq : x ≠ k) :
    Info q x k d g m t (role x k m) := by
  induction ht generalizing d g x k with
  | @var sg j a loc _ =>
    by_cases isx : j = x
    · subst j
      cases env.2.2.1 with
      | inl slot =>
        have e := Option.some.inj (loc.symm.trans slot.1)
        subst a
        simpa [role] using
          (show Info q x k d g (.var x) R .xmark from
            ⟨rfl, .mu .arr, .var slot.2 (packageProper q)⟩)
      | inr slot => rw [slot.1] at loc; cases loc
    · by_cases isk : j = k
      · subst j
        have e := Option.some.inj (loc.symm.trans env.1)
        subst a
        simpa [role,isx] using
          (show Info q x k d g (.var k) endR .kmark from
            ⟨.arr, .var env.2.1 selectorProper⟩)
      · have target : g[j]? = some B := env.2.2.2 j a isx isk loc
        have bottom : SystemF d g (.var j) B := .var target (.all (.var rfl))
        simpa [role,isx,isk] using
          (show Info q x k d g (.var j) a .other from fun _ p => .inst bottom p)
  | @lam a s b c _ _ ih =>
    have hb := ih (d := d) hn (more (a := a) env) (by omega)
    obtain ⟨ty,pk,hbody⟩ := someType hb
    refine ⟨⟨a,c,.arr⟩,⟨_,.arr (.all (.var rfl)) pk,.lam (.all (.var rfl)) hbody⟩,?_⟩
    intro view n hnN z pz
    cases view
    change bound q (x+1) (k+1) b + 1 ≤ n at hnN
    cases n with
    | zero => omega
    | succ n =>
      have lower : bound q (x+1) (k+1) b ≤ n := by omega
      exact .lam (.all (.var rfl)) (atStream hb streamView n lower z pz)
  | @app s f a c u _ _ ihf ihu =>
    have hu := ihu (d := d) hn.2.1 env neq
    change Info q x k d g (.app f u) c (nextRole (role x k f))
    cases tag : role x k f with
    | lam =>
      have hf := ihf (d := d) hn.1 env neq
      rw [tag] at hf
      obtain ⟨b,eq⟩ := lambdaRole tag
      exact False.elim (hn.2.2 b eq)
    | other =>
      have hf := ihf (d := d) hn.1 env neq
      rw [tag] at hf
      obtain ⟨ty,pk,arg⟩ := someType hu
      exact fun z pz => .app (hf _ (.arr pk pz)) arg
    | kmark =>
      have hf := ihf (d := d) hn.1 env neq
      rw [tag] at hf
      obtain ⟨view,mark⟩ := hf
      cases view
      refine ⟨streamView,?_⟩
      intro n hnN z pz
      change bound q x k f + bound q x k u + 1 ≤ n at hnN
      cases n with
      | zero => omega
      | succ n =>
        have lower : bound q x k u ≤ n := by omega
        have arg := atStream hu streamView n lower z pz
        have op : SystemF d g f (.arr (tower z n) (.arr B (tower z n))) :=
          .inst mark (towerProper z pz n)
        exact .app op arg
    | xmark =>
      have hf := ihf (d := d) hn.1 env neq
      rw [tag] at hf
      obtain ⟨eq,view,mark⟩ := hf
      cases eq
      cases view
      refine ⟨streamView,?_⟩
      intro n hnN z pz
      change bound q x k (.var x) + bound q x k u + 1 ≤ n at hnN
      simp [bound] at hnN
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ n by omega)
      have op : SystemF d g (.var x) (.arr B (tower z n)) := by
        have inst := SystemF.inst mark (towerProper z pz (r+1))
        rw [packageInst] at inst
        change SystemF d g (.var x) (tower (tower z (r+1)) (q+1)) at inst
        have eqTower : tower (tower z (r+1)) (q+1) =
            .arr B (tower z (q+r+1)) := by
          rw [towerAdd]
          simp [tower, Nat.add_comm, Nat.add_left_comm]
        rw [eqTower] at inst
        simpa [hr, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using inst
      exact .app op (atAtom hu (.atom) B bottomProper)
    | tail =>
      have hf := ihf (d := d) hn.1 env neq
      rw [tag] at hf
      obtain ⟨view,wide⟩ := hf
      have e : (Positive.Ty.arr a c) = outR :=
        (uniqueView view (.arr : View (.arr a c) (.arr a c))).symm
      cases e
      refine ⟨streamView,?_⟩
      intro n hnN z pz
      change bound q x k f + bound q x k u + 1 ≤ n at hnN
      have op := wide (n+1) (by omega) z pz
      exact .app op (atAtom hu (.atom) B bottomProper)
  | fold _ _ ih =>
    exact transportInfo (ih hn env neq) (fun _ => ⟨View.mu,fun | .mu v => v⟩)
  | unfold _ ih =>
    exact transportInfo (ih hn env neq) (fun _ => ⟨fun | .mu v => v,View.mu⟩)

private theorem packageOfCofinal (q : Nat) (h : Cofinal q 1 0 [.star] [selector] u)
    (large : bound q 1 0 u ≤ q+1) : SystemF [] [selector] u (package q) := by
  apply SystemF.gen
  rw [show [selector].map (Ty.rename Nat.succ) = [selector] by simp [selectorRename]]
  have typed := h (q+1) large (.var 0) (.var rfl)
  simpa [package, tower] using typed

private theorem envProducer (q : Nat) : Env q 1 0 [endR] [selector] := by
  refine ⟨rfl,rfl,?_,?_⟩
  · right; simp
  · intro j t jx jk loc
    cases j with
    | zero => exact False.elim (jk rfl)
    | succ j => simp at loc

private theorem envBody (q : Nat) : Env q 0 1 [R,endR] [package q,selector] := by
  refine ⟨rfl,rfl,?_,?_⟩
  · left; exact ⟨rfl,rfl⟩
  · intro j t jx jk loc
    cases j with
    | zero => exact False.elim (jx rfl)
    | succ j =>
      cases j with
      | zero => exact False.elim (jk rfl)
      | succ j => simp at loc

/-! A real stream seed is now present.  It is deliberately interpreted by B:
    B is itself the zero-argument package `∀T.T`, so it can be instantiated
    to every finite stream tower.  The fresh x remains the only declaration
    that needs the q-dependent package. -/
private theorem envProducerSeed (q : Nat) :
    Env q 2 1 [R,endR] [B,selector] := by
  refine ⟨rfl,rfl,?_,?_⟩
  · right; simp
  · intro j t jx jk loc
    cases j with
    | zero => exact rfl
    | succ j =>
      cases j with
      | zero => exact False.elim (jk rfl)
      | succ j => simp at loc

private theorem envBodySeed (q : Nat) :
    Env q 0 2 [R,R,endR] [package q,B,selector] := by
  refine ⟨rfl,rfl,?_,?_⟩
  · left; exact ⟨rfl,rfl⟩
  · intro j t jx jk loc
    cases j with
    | zero => exact False.elim (jx rfl)
    | succ j =>
      cases j with
      | zero => exact rfl
      | succ j =>
        cases j with
        | zero => exact False.elim (jk rfl)
        | succ j => simp at loc

private theorem packageOfCofinalSeed (q : Nat)
    (h : Cofinal q 2 1 [.star] [B,selector] u)
    (large : bound q 2 1 u ≤ q+1) :
    SystemF [] [B,selector] u (package q) := by
  apply SystemF.gen
  rw [show [B,selector].map (Ty.rename Nat.succ) = [B,selector] by
    simp [bottomRename, selectorRename]]
  have typed := h (q+1) large (.var 0) (.var rfl)
  simpa [package, tower] using typed

/-! Nonvacuous fixed-stream let theorem.  The producer u is typed in the
    context `s:R, k:R→R`; the outer subject binds that actual seed s. -/
theorem nonlinearLetSeed
    (hnB : Q029NormalSpine.Normal b)
    (hnU : Q029NormalSpine.Normal u)
    (hb : Positive.HasType [R,R,endR] b a)
    (hu : Positive.HasType [R,endR] u R) :
    ∃ t, Proper [] t ∧
      SystemF [] [] (.lam (.lam (.app (.lam b) u)))
        (.arr selector (.arr B t)) ∧
      SystemF [] [] (.app (.lam (.lam (.app (.lam b) u))) Term.kestrel)
        (.arr B t) := by
  let q := nodes u
  have scopeU : Q001Basis.InScope 2 u := by
    simpa using (Q001Basis.scopeOfPositive hu)
  have large : bound q 2 1 u ≤ q+1 := by
    have hle := boundLeNodes (q := q) (x := 2) (k := 1) scopeU (by omega)
    dsimp [q] at hle ⊢
    omega
  have producer : Info q 2 1 [.star] [B,selector] u R (role 2 1 u) :=
    interpret (d := [.star]) (q := q) (x := 2) (k := 1) hu hnU
      (envProducerSeed q) (by omega)
  have producerCof : Cofinal q 2 1 [.star] [B,selector] u :=
    atStream producer streamView
  have upack : SystemF [] [B,selector] u (package q) :=
    packageOfCofinalSeed q producerCof large
  have body : Info q 0 2 [] [package q,B,selector] b a (role 0 2 b) :=
    interpret (d := []) (q := q) (x := 0) (k := 2) hb hnB
      (envBodySeed q) (by omega)
  obtain ⟨t,pt,bt⟩ := someType body
  have inner : SystemF [] [B,selector] (.lam b) (.arr (package q) t) :=
    .lam (packageProper q) bt
  have redex : SystemF [] [B,selector] (.app (.lam b) u) t :=
    .app inner upack
  have seedBody : SystemF [] [selector] (.lam (.app (.lam b) u))
      (.arr B t) := .lam bottomProper redex
  have op : SystemF [] [] (.lam (.lam (.app (.lam b) u)))
      (.arr selector (.arr B t)) := .lam selectorProper seedBody
  have k : SystemF [] [] Term.kestrel selector :=
    .gen (.lam (.var rfl) (.lam bottomProper (.var rfl (.var rfl))))
  exact ⟨t,pt,op,.app op k⟩

theorem sourceNonlinearLetSeed
    (hb : Positive.HasType [R,R,endR] b a)
    (hu : Positive.HasType [R,endR] u R) :
    Positive.HasType [] (.lam (.lam (.app (.lam b) u)))
      (.arr endR (.arr R a)) := by
  exact .lam rfl (.lam rfl (.app (.lam rfl hb) hu))

/-! The actual nonlinear fixed-stream let.  The package is shared by every
    occurrence of `x`, so no linearity assumption is hidden here. -/
theorem nonlinearLet
    (q : Nat) (large : bound q 1 0 u ≤ q+1)
    (hnB : Q029NormalSpine.Normal b)
    (hnU : Q029NormalSpine.Normal u)
    (hb : Positive.HasType [R,endR] b a)
    (hu : Positive.HasType [endR] u R) :
    ∃ t, Proper [] t ∧
      SystemF [] [] (.lam (.app (.lam b) u)) (.arr selector t) ∧
      SystemF [] [] (.app (.lam (.app (.lam b) u)) Term.kestrel) t := by
  have producer : Info q 1 0 [.star] [selector] u R (role 1 0 u) :=
    interpret (d := [.star]) (q := q) (x := 1) (k := 0) hu hnU (envProducer q) (by omega)
  have producerCof : Cofinal q 1 0 [.star] [selector] u :=
    atStream producer streamView
  have upack : SystemF [] [selector] u (package q) :=
    packageOfCofinal q producerCof large
  have body : Info q 0 1 [] [package q,selector] b a (role 0 1 b) :=
    interpret (d := []) (q := q) (x := 0) (k := 1) hb hnB (envBody q) (by omega)
  obtain ⟨t,pt,bt⟩ := someType body
  have inner : SystemF [] [selector] (.lam b) (.arr (package q) t) :=
    .lam (packageProper q) bt
  have redex : SystemF [] [selector] (.app (.lam b) u) t := .app inner upack
  have op : SystemF [] [] (.lam (.app (.lam b) u)) (.arr selector t) :=
    .lam selectorProper redex
  have k : SystemF [] [] Term.kestrel selector :=
    .gen (.lam (.var rfl) (.lam (.all (.var rfl)) (.var rfl (.var rfl))))
  exact ⟨t,pt,op,.app op k⟩

theorem sourceNonlinearLet
    (hb : Positive.HasType [R,endR] b a)
    (hu : Positive.HasType [endR] u R) :
    Positive.HasType [] (.lam (.app (.lam b) u)) (.arr endR a) := by
  exact .lam rfl (.app (.lam rfl hb) hu)

namespace Control

private abbrev hTy : Positive.Ty := .arr R (.arr R R)

/-! `x` is used twice, and the second use is itself the result of consuming
    one stream element.  The producer is the actual application `k s`. -/
def body : Term :=
  .lam (.lam (.app
    (.app (.var 1) (.var 2))
    (.app (.var 2) (.var 0))))

def producer : Term := .app (.var 1) (.var 0)

def operator : Term := .lam (.lam (.app (.lam body) producer))

theorem bodyTyping : Positive.HasType [R,R,endR] body
    (.arr hTy (.arr o R)) := by
  have x : Positive.HasType [o,hTy,R,R,endR] (.var 2) R := .var rfl rfl
  have w : Positive.HasType [o,hTy,R,R,endR] (.var 0) o := .var rfl rfl
  have h : Positive.HasType [o,hTy,R,R,endR] (.var 1) hTy := .var rfl rfl
  have xw : Positive.HasType [o,hTy,R,R,endR] (.app (.var 2) (.var 0)) R :=
    .app (.unfold x) w
  have hxx : Positive.HasType [o,hTy,R,R,endR]
      (.app (.app (.var 1) (.var 2)) (.app (.var 2) (.var 0))) R :=
    .app (.app h x) xw
  exact .lam rfl (.lam rfl hxx)

theorem producerTyping : Positive.HasType [R,endR] producer R :=
  .app (.var rfl rfl) (.var rfl rfl)

theorem bodyNormal : Q029NormalSpine.Normal body := by
  simp [body, Q029NormalSpine.Normal]

theorem producerNormal : Q029NormalSpine.Normal producer := by
  simp [producer, Q029NormalSpine.Normal]

theorem source : Positive.HasType [] operator
    (.arr endR (.arr R (.arr hTy (.arr o R)))) :=
  sourceNonlinearLetSeed bodyTyping producerTyping

theorem target : ∃ t, Proper [] t ∧
    SystemF [] [] (.app operator Term.kestrel) (.arr B t) := by
  obtain ⟨t,pt,_,typed⟩ := nonlinearLetSeed bodyNormal producerNormal
    bodyTyping producerTyping
  exact ⟨t,pt,typed⟩

end Control

end Problem5.Work.Q058StreamLet
