import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q050CycleConsumer

namespace Problem5.Work.Q057SimpleStream

open Omega
open Q014Translation (SimpleTy streamCode)
open Q043ConsumerSets (Proper SystemF)
open Q001Basis (InScope)

private abbrev src (a : SimpleTy) := a.code id
private abbrev endR (d : SimpleTy) := Positive.Ty.arr (streamCode d) (streamCode d)
private abbrev outR (d : SimpleTy) := Positive.Ty.arr (src d) (streamCode d)
private abbrev B := Q025UniversalDomains.bottom

def element : SimpleTy → Ty
  | .atom _ => B
  | .arr a b => .arr (element a) (element b)

def selector (d : SimpleTy) := Ty.all .star (.arr (.var 0) (.arr (element d) (.var 0)))

private theorem pb : Proper k B := .all (.var rfl)
theorem elementProper (d : SimpleTy) : Proper k (element d) := by
  induction d with
  | atom => exact pb
  | arr a b ha hb => exact .arr ha hb

theorem elementSub (d : SimpleTy) (s : Nat → Ty) : (element d).subst s = element d := by
  induction d with
  | atom => rfl
  | arr a b ha hb => simp [element,Ty.subst,ha,hb]

private theorem selProper (d : SimpleTy) : Proper k (selector d) :=
  .all (.arr (.var rfl) (.arr (elementProper d) (.var rfl)))

theorem kSelector (d : SimpleTy) : SystemF k g Term.kestrel (selector d) :=
  .gen (.lam (.var rfl) (.lam (elementProper d) (.var rfl (.var rfl))))

/-- Finite unfolding at the head only. Exposed arrow children keep their source types. -/
private inductive View : Positive.Ty → Positive.Ty → Prop where
  | atom : View (.var i) (.var i)
  | arr : View (.arr a b) (.arr a b)
  | mu : View (Positive.unfoldBody t) a → View (.mu t) a

private theorem unique (h : View t a) (j : View t b) : a = b := by
  induction h generalizing b with
  | atom | arr => cases j; rfl
  | mu _ ih => cases j with | mu v => exact ih v

private theorem simpleView (a : SimpleTy) : View (src a) (src a) := by
  cases a with
  | atom => exact .atom
  | arr => exact .arr

private theorem srcInj {a b : SimpleTy} (eq : src a = src b) : a = b := by
  induction a generalizing b with
  | atom => cases b <;> cases eq; rfl
  | arr x y ha hb =>
    cases b with
    | atom => cases eq
    | arr c e =>
      obtain ⟨ac,be⟩ := Positive.Ty.arr.inj eq
      rw [ha ac,hb be]

private theorem notMu (a d : SimpleTy) : src a ≠ streamCode d := by cases a <;> intro eq <;> cases eq

private theorem notStreamArrow (a d : SimpleTy) (x : Positive.Ty) : src a ≠ .arr x (streamCode d) := by
  intro eq
  cases a with
  | atom => cases eq
  | arr a b => exact notMu b d (Positive.Ty.arr.inj eq).2

private theorem noSimpleStreamInput (s d : SimpleTy) (e : src s = .arr x y)
    (vx : View x (outR d)) : False := by
  cases s with
  | atom => cases e
  | arr a b =>
    have ex := (Positive.Ty.arr.inj e).1
    exact notStreamArrow a d _ (unique (simpleView a) (ex ▸ vx))

private abbrev streamBody (d : SimpleTy) := Positive.Ty.arr (d.code Nat.succ) (.var 0)

private theorem opened (d : SimpleTy) : Positive.unfoldBody (streamBody d) = outR d := by
  have shift (a : SimpleTy) (s : Nat → Positive.Ty) (off : ∀ i, s (i+1) = .var i) :
      (a.code Nat.succ).subst s = src a := by
    induction a with
    | atom i => exact off i
    | arr a b ha hb => simp only [src,SimpleTy.code,Positive.Ty.subst] at ha hb ⊢; rw [ha,hb]
  change Positive.Ty.arr ((d.code Nat.succ).subst _) (streamCode d) = outR d
  rw [shift d _ (fun _ => rfl)]

private theorem streamView (d : SimpleTy) : View (streamCode d) (outR d) := by
  apply View.mu
  rw [opened d]
  exact .arr

def tower (d : SimpleTy) : Nat → Ty
  | 0 => B
  | n+1 => .arr (element d) (tower d n)

theorem towerProper (d : SimpleTy) (n : Nat) : Proper k (tower d n) := by
  induction n with
  | zero => exact pb
  | succ _ ih => exact .arr (elementProper d) ih

/-- A common declaration can send each tower to some tower at least as long,
    in the same term context. The output length may depend on the input. -/
def TowerAction (d : SimpleTy) (y : Ty) : Prop :=
  ∀ {g m}, SystemF [] g m y → ∀ j, ∃ k, j ≤ k ∧
    SystemF [] g m (.arr (tower d j) (tower d k))

/-- For every requested output height, all sufficiently tall inputs have an
    instance reaching that height. The output may be shorter than the input. -/
def CofinalAction (d : SimpleTy) (y : Ty) : Prop :=
  ∀ {g m}, SystemF [] g m y → ∀ n, ∃ threshold : Nat, ∀ j, threshold ≤ j →
    ∃ k, n ≤ k ∧ SystemF [] g m (.arr (tower d j) (tower d k))

theorem cofinalOfTower (h : TowerAction d y) : CofinalAction d y := by
  intro g m op n
  refine ⟨n,fun j enough => ?_⟩
  obtain ⟨k,le,typed⟩ := h op j
  exact ⟨k,Nat.le_trans enough le,typed⟩

private theorem selectorAction (d : SimpleTy) : TowerAction d (selector d) := by
  intro g m h j
  refine ⟨j+1, Nat.le_succ j, ?_⟩
  simpa [selector,tower,Omega.instantiate,Omega.Ty.subst,elementSub] using h.inst (towerProper d j)

private abbrev Flexible (g : List Ty) (m : Term) := ∀ t, Proper [] t → SystemF [] g m t
private abbrev Cofinal (d : SimpleTy) (g : List Ty) (m : Term) :=
  ∀ n, ∃ j, n ≤ j ∧ SystemF [] g m (tower d j)
private abbrev Typed (g : List Ty) (m : Term) := ∃ t, Proper [] t ∧ SystemF [] g m t

/-- The simple case records a neutral head whose declaration is being used
    at a particular simple type. Its later operands must use its domain. -/
private inductive Info (d : SimpleTy) (g : List Ty) (m : Term) (t : Positive.Ty) : Prop where
  | flex : Flexible g m → Info d g m t
  | simple (a : SimpleTy) : View t (src a) → SystemF [] g m (element a) → Info d g m t
  | marker : View t (endR d) → Proper [] y → SystemF [] g m y → CofinalAction d y → Info d g m t
  | cast : View t (.arr x y) → View x (outR d) → View y (outR d) →
      SystemF [] g m Q027NormalTest.P → Info d g m t
  | tail : View t (outR d) → Cofinal d g m → Info d g m t
  | lam : (∃ b, m = .lam b) → Typed g m →
      (∀ a, View t (src a) → SystemF [] g m (element a)) →
      (View t (outR d) → Cofinal d g m) → Info d g m t

private theorem transport (h : Info d g m t) (eq : ∀ z, View t z ↔ View u z) : Info d g m u := by
  cases h with
  | flex use => exact .flex use
  | simple a v ty => exact .simple a ((eq _).mp v) ty
  | marker v p use action => exact .marker ((eq _).mp v) p use action
  | cast v x y p => exact .cast ((eq _).mp v) x y p
  | tail v cof => exact .tail ((eq _).mp v) cof
  | lam shape ty simple cof =>
    exact .lam shape ty (fun a v => simple a ((eq _).mpr v)) (fun v => cof ((eq _).mpr v))

private theorem someType (h : Info d g m t) : Typed g m := by
  cases h with
  | flex use => exact ⟨B,pb,use B pb⟩
  | simple a _ ty => exact ⟨_,elementProper a,ty⟩
  | marker _ p ty _ => exact ⟨_,p,ty⟩
  | cast _ _ _ ty => exact ⟨_,.all (.arr (.var rfl) (.var rfl)),ty⟩
  | tail _ cof => obtain ⟨j,_,ty⟩ := cof 0; exact ⟨_,towerProper d j,ty⟩
  | lam _ ty _ _ => exact ty

private theorem atSimple (h : Info d g m t) (a : SimpleTy) (view : View t (src a)) :
    SystemF [] g m (element a) := by
  cases h with
  | flex use => exact use _ (elementProper a)
  | simple b v ty => exact srcInj (unique v view) ▸ ty
  | marker v _ _ _ | tail v _ => exact False.elim (notStreamArrow a d _ (unique view v))
  | cast v x _ _ => exact False.elim (noSimpleStreamInput a d (unique view v) x)
  | lam _ _ simple _ => exact simple a view

private theorem atStream (h : Info d g m t) (view : View t (outR d)) : Cofinal d g m := by
  cases h with
  | flex use => exact fun n => ⟨n,Nat.le_refl _,use _ (towerProper d n)⟩
  | simple a v _ => exact False.elim (notStreamArrow a d _ (unique v view))
  | marker v _ _ _ => exact False.elim (notMu d d (Positive.Ty.arr.inj (unique view v)).1)
  | cast v x _ _ =>
    have ex := (Positive.Ty.arr.inj (unique view v)).1
    exact False.elim (notStreamArrow d d _ (unique (simpleView d) (ex ▸ x)))
  | tail _ cof => exact cof
  | lam _ _ _ cof => exact cof view

private inductive Entry (d : SimpleTy) : Positive.Ty → Ty → Prop where
  | flex : Entry d a B
  | simple (a : SimpleTy) : Entry d (src a) (element a)
  | marker : Proper [] y → CofinalAction d y → Entry d (endR d) y
  | cast : View x (outR d) → View y (outR d) → Entry d (.arr x y) Q027NormalTest.P

private def Env (d : SimpleTy) (s : List Positive.Ty) (g : List Ty) :=
  ∀ (i : Nat) a, s[i]? = some a → ∃ t, g[i]? = some t ∧ Entry d a t

private theorem more (env : Env d s g) (e : Entry d a t) : Env d (a :: s) (t :: g) := by
  intro i b loc
  cases i with
  | zero => cases loc; exact ⟨_,rfl,e⟩
  | succ i => exact env i b loc

private theorem interpret (ht : Positive.HasType s m t) (hn : Q029NormalSpine.Normal m)
    (d : SimpleTy) (env : Env d s g) : Info d g m t := by
  induction ht generalizing g with
  | var loc _ =>
    obtain ⟨_,slot,e⟩ := env _ _ loc
    cases e with
    | flex =>
      have v := SystemF.var slot (pb (k := []))
      exact .flex (fun _ p => .inst v p)
    | simple a => exact .simple a (simpleView a) (.var slot (elementProper a))
    | marker p action => exact .marker .arr p (.var slot p) action
    | cast vx vy => exact .cast .arr vx vy (.var slot (.all (.arr (.var rfl) (.var rfl))))
  | @lam a s b c _ _ ih =>
    obtain ⟨_,pt,body⟩ := someType (ih hn (more env (.flex (a := a))))
    refine .lam ⟨_,rfl⟩ ⟨_,.arr pb pt,.lam pb body⟩ ?_ ?_
    · intro simple v
      cases simple with
      | atom => cases v
      | arr x y =>
        cases v
        exact .lam (elementProper x) (atSimple (ih hn (more env (.simple x))) y (simpleView y))
    · intro v n
      cases v
      obtain ⟨j,lower,typed⟩ := atStream (ih hn (more env (.simple d))) (streamView d) n
      exact ⟨j+1,by omega,.lam (elementProper d) typed⟩
  | @app s f a c u _ _ ihf ihu =>
    have hu := ihu hn.2.1 env
    cases ihf hn.1 env with
    | flex use =>
      obtain ⟨_,pk,arg⟩ := someType hu
      exact .flex (fun _ kt => .app (use _ (.arr pk kt)) arg)
    | simple simple v typed =>
      cases simple with
      | atom => cases v
      | arr x y =>
        cases v
        exact .simple y (simpleView y) (.app typed (atSimple hu x (simpleView x)))
    | marker v _ k action =>
      cases v
      refine .tail (streamView d) ?_
      intro n
      obtain ⟨threshold,run⟩ := action k n
      obtain ⟨j,enough,arg⟩ := atStream hu (streamView d) threshold
      obtain ⟨l,le,op⟩ := run j enough
      exact ⟨l,le,.app op arg⟩
    | cast v vx vy idAt =>
      cases v
      refine .tail vy (fun n => ?_)
      obtain ⟨j,lower,arg⟩ := atStream hu vx n
      exact ⟨j,lower,.app (.inst idAt (towerProper d j)) arg⟩
    | tail v cof =>
      cases v
      refine .tail (streamView d) ?_
      intro n
      obtain ⟨j,lower,op⟩ := cof (n+1)
      cases j with
      | zero => omega
      | succ j => exact ⟨j,by omega,.app op (atSimple hu d (simpleView d))⟩
    | lam eq _ _ _ => obtain ⟨_,bad⟩ := eq; exact False.elim (hn.2.2 _ bad)
  | fold _ _ ih => exact transport (ih hn env) (fun _ => ⟨View.mu,fun | .mu v => v⟩)
  | unfold _ ih => exact transport (ih hn env) (fun _ => ⟨fun | .mu v => v,View.mu⟩)

private theorem bodyAt (h : Positive.HasType g m t) (eq : m = .lam b) (v : View t (.arr a c)) :
    Positive.HasType (a :: g) b c := by
  induction h with
  | var | app => cases eq
  | lam _ hb _ => cases eq; cases v; exact hb
  | fold _ _ ih => cases v with | mu view => exact ih eq view
  | unfold _ ih => exact ih eq (.mu v)

private theorem closedLam (m : Term) (sc : InScope 0 m) (hn : Q029NormalSpine.Normal m) :
    ∃ b, m = .lam b := by
  induction m with
  | var => exact False.elim (Nat.not_lt_zero _ sc)
  | lam b => exact ⟨b,rfl⟩
  | app _ _ f _ =>
    obtain ⟨b,eq⟩ := f sc.1 hn.1
    exact False.elim (hn.2.2 b eq)

private theorem emptyEnv (d : SimpleTy) : Env d [] [] := by intro i a loc; simp at loc

/-- A closed normal positive stream client accepts any proper declaration
    whose instances preserve cofinal tower lengths. -/
theorem normalClientAt (d : SimpleTy) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (endR d) a)) (p : Proper [] y) (action : TowerAction d y) :
    ∃ t, Proper [] t ∧ SystemF [] [] h (.arr y t) := by
  obtain ⟨b,rfl⟩ := closedLam h (Q001Basis.scopeOfPositive hp) hn
  have env := more (emptyEnv d) (Entry.marker p (cofinalOfTower action))
  obtain ⟨t,pt,body⟩ := someType (interpret (bodyAt hp rfl .arr) hn d env)
  exact ⟨t,pt,.lam p body⟩

/-- A finite list of stream endomorphism inputs in the positive calculus. -/
def sourceInputs (d : SimpleTy) : List Ty → Positive.Ty → Positive.Ty
  | [], t => t
  | _ :: ys, t => .arr (endR d) (sourceInputs d ys t)

def targetInputs : List Ty → Ty → Ty
  | [], t => t
  | y :: ys, t => .arr y (targetInputs ys t)

private theorem inputsProper (ok : ∀ y ∈ ys, Proper [] y) (pt : Proper [] t) :
    Proper [] (targetInputs ys t) := by
  induction ys with
  | nil => exact pt
  | cons y ys ih => exact .arr (ok y (by simp)) (ih (fun z mem => ok z (by simp [mem])))

private theorem neutralInput (h : Info d g m (.arr (endR d) t)) (neutral : ∀ b, m ≠ .lam b) :
    Flexible g m := by
  cases h with
  | flex use => exact use
  | simple a v _ =>
    cases a with
    | atom => cases v
    | arr a b =>
      have e := (Positive.Ty.arr.inj (unique View.arr v)).1
      exact False.elim (notStreamArrow a d _ e.symm)
  | marker v _ _ _ => cases v
  | cast v vx _ _ =>
    cases v
    have e := (Positive.Ty.arr.inj (unique View.arr vx)).1
    exact False.elim (notMu d d e.symm)
  | tail v _ =>
    have e := (Positive.Ty.arr.inj (unique View.arr v)).1
    exact False.elim (notStreamArrow d d _ e.symm)
  | lam eq _ _ _ => obtain ⟨b,bad⟩ := eq; exact False.elim (neutral b bad)

private theorem inputList {d : SimpleTy} (ys : List Ty) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType s h (sourceInputs d ys a)) (env : Env d s g)
    (actions : ∀ y ∈ ys, Proper [] y ∧ CofinalAction d y) :
    ∃ t, Proper [] t ∧ SystemF [] g h (targetInputs ys t) := by
  induction ys generalizing s g h with
  | nil => exact someType (interpret hp hn d env)
  | cons y ys ih =>
    obtain ⟨py,action⟩ := actions y (by simp)
    have rest : ∀ z ∈ ys, Proper [] z ∧ CofinalAction d z := fun z mem => actions z (by simp [mem])
    by_cases isLam : ∃ b, h = .lam b
    · obtain ⟨b,rfl⟩ := isLam
      obtain ⟨t,pt,body⟩ := ih (h := b) hn (bodyAt hp rfl .arr) (more env (.marker py action)) rest
      exact ⟨t,pt,.lam py body⟩
    · have free := neutralInput (interpret hp hn d env) (fun b e => isLam ⟨b,e⟩)
      exact ⟨B,pb,free _ (.arr py (inputsProper (fun z mem => (rest z mem).1) pb))⟩

/-- A normal positive client supports every given finite list of cofinal
    stream operations. Each operation has one shared declaration in the raw client. -/
theorem normalInputsAt (d : SimpleTy) (ys : List Ty) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (sourceInputs d ys a))
    (actions : ∀ y ∈ ys, Proper [] y ∧ CofinalAction d y) (g : List Ty) :
    ∃ t, Proper [] t ∧ SystemF [] g h (targetInputs ys t) :=
  inputList ys hn hp (fun _ _ loc => by simp at loc) actions

/-- One actual input in System F suffices for all closed normal H at this
    positive stream endomorphism. The number of uses of k is unrestricted. -/
theorem normalClient (d : SimpleTy) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (endR d) a)) :
    ∃ t, Proper [] t ∧ SystemF [] [] h (.arr (selector d) t) ∧
      SystemF [] [] (.app h Term.kestrel) t := by
  obtain ⟨t,p,op⟩ := normalClientAt d hn hp (selProper d) (selectorAction d)
  exact ⟨t,p,op,.app op (kSelector d)⟩

theorem normalEscapes (d : SimpleTy) (hn : Q029NormalSpine.Normal h)
    (hp : Positive.HasType [] h (.arr (endR d) a)) : ¬Q050CycleConsumer.ForcesCycle h := by
  obtain ⟨_,_,op,_⟩ := normalClient d hn hp
  exact fun all => Q050CycleConsumer.rejectsK (all _ _ (Q043ConsumerSets.embed op)) (Q043ConsumerSets.embed (kSelector d))

/-- The native one-stream language of Q014 is covered directly. -/
theorem oneStreamClient (d : SimpleTy) (hn : Q029NormalSpine.Normal h)
    (hp : Q014Translation.Source d [] h (.arr (.arr .stream .stream) a)) :
    ∃ t, SystemF [] [] (.app h Term.kestrel) t := by
  obtain ⟨t,_,_,hk⟩ := normalClient d hn (Q014Translation.sourcePositive hp)
  exact ⟨t,hk⟩

/-- The two source casts have one shared declaration each. Both are supplied
    with the literal I. Arbitrarily many uses, including nested uses, are allowed. -/
theorem normalCastClient (d : SimpleTy) (hn : Q029NormalSpine.Normal b)
    (hp : Positive.HasType [] (.lam (.lam b))
      (.arr (.arr (outR d) (streamCode d)) (.arr (.arr (streamCode d) (outR d)) a))) :
    ∃ t, Proper [] t ∧
      SystemF [] [] (.lam (.lam b)) (.arr Q027NormalTest.P (.arr Q027NormalTest.P t)) ∧
      SystemF [] [] (.app (.app (.lam (.lam b)) Term.identity) Term.identity) t := by
  have pk : Proper [] Q027NormalTest.P := .all (.arr (.var rfl) (.var rfl))
  have idp : SystemF [] [] Term.identity Q027NormalTest.P := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have env := more (more (emptyEnv d) (Entry.cast View.arr (streamView d)))
    (Entry.cast (streamView d) View.arr)
  obtain ⟨t,p,body⟩ := someType (interpret (bodyAt (bodyAt hp rfl .arr) rfl .arr) hn d env)
  have op := SystemF.lam pk (SystemF.lam pk body)
  exact ⟨t,p,op,.app (.app op idp) idp⟩

open Q016Identity (Client Slot)

/-- Fold and unfold occupy the two nearest slots in a Q016 normality test.
    Index 1 is the outer fold binder; index 0 is the inner unfold binder. -/
def slotIndex (o : Slot) := if o.fold then 1 else 0

private theorem validStream (d : SimpleTy) : Positive.valid (streamCode d) = true :=
  Q001Basis.resultValid (Q014Translation.sourcePositive
    (show Q014Translation.Source d [.stream] (.var 0) .stream from .var rfl))

private def slots (d : SimpleTy) :=
  [Q016Identity.operation (streamBody d) (validStream d) false,
   Q016Identity.operation (streamBody d) (validStream d) true]

/-- A check on the original one-body source certificate. It suffices that
    filling the actual shared cast slots with variables yields a normal body. -/
theorem normalFilling (d : SimpleTy) (h : Q016Identity.Typed [] c a)
    (one : Q016Identity.OneBody (streamBody d) c)
    (hn : Q029NormalSpine.Normal (c.fill 0 2 slotIndex)) : Omega.Typable c.erase := by
  have cover (s : Slot) (mem : s ∈ c.slots) : (slots d)[slotIndex s]? = some s := by
    obtain ⟨f,b,ok⟩ := s
    have e : b = streamBody d := one _ mem
    subst b
    cases f <;> rfl
  have pos := Q002.toPositive (Q016Identity.ordinaryUnfold (Q016Identity.headOrdinary h cover))
  change Positive.HasType [] (.lam (.lam (c.fill 0 2 slotIndex)))
    (.arr (.arr (Positive.unfoldBody (streamBody d)) (streamCode d))
      (.arr (.arr (streamCode d) (Positive.unfoldBody (streamBody d))) a)) at pos
  rw [opened d] at pos
  obtain ⟨_,_,_,typed⟩ := normalCastClient d hn pos
  exact Q001Basis.stepsKeep Q015Reduction.typableSubjectReduction
    (Q016Identity.recoverSource h (slots d) slotIndex) ⟨[],[],_,by simp,Q043ConsumerSets.embed typed⟩

namespace Control

/-- An element takes a function, D = (o → o) → o. -/
def higher := SimpleTy.arr (.arr (.atom 0) (.atom 0)) (.atom 0)
private abbrev cell : Term := .lam (.app (.var 2) (.lam (.app (.var 1) (.lam (.app (.var 1) (.var 0))))))
private abbrev arg : Term := .lam (.app (.var 0) (.var 1))

/-- λk r x. (k (λd. r (λf. d (λv. f v)))) (λf. f x). -/
def client := Term.lam (.lam (.lam (.app (.app (.var 2) cell) arg)))

theorem highSource : Q014Translation.Source higher [] client
    (.arr (.arr .stream .stream) (.arr .stream (.arr (.atom 0) .stream))) := by
  apply Q014Translation.Source.lam
  apply Q014Translation.Source.lam
  apply Q014Translation.Source.lam
  apply Q014Translation.Source.app
  · apply Q014Translation.Source.unfold
    apply Q014Translation.Source.app (Q014Translation.Source.var rfl)
    apply Q014Translation.Source.fold
    apply Q014Translation.Source.lam
    apply Q014Translation.Source.app (Q014Translation.Source.unfold (.var rfl))
    exact .lam (.app (.var rfl) (.lam (.app (.var rfl) (.var rfl))))
  · exact .lam (.app (.var rfl) (.var rfl))

theorem highTarget : ∃ t, SystemF [] [] (.app client Term.kestrel) t :=
  oneStreamClient higher (by simp [client,cell,arg,Q029NormalSpine.Normal]) highSource

/-- The actual final stream argument here cannot receive bottom, even in full Fω. -/
theorem finalArgNotBottom : ¬HasType d g arg B := by
  intro h
  have bound := Q020Spine.leadingLambdaBoundAt h (.all .var)
  exact Nat.not_succ_le_zero _ bound

private def op (fold : Bool) := Q016Identity.operation (streamBody higher) (validStream higher) fold

/-- λr u. (down (up (λx.r))) u, with two actual calls on the one stream. -/
def castExample : Client := .lam (.lam (.app (.call (op false) (.call (op true) (.lam (.var 2)))) (.var 0)))

theorem nonnormalErasure :
    ¬Q029NormalSpine.Normal castExample.erase ∧
    Q029NormalSpine.Normal (castExample.fill 0 2 slotIndex) ∧
    Omega.Typable castExample.erase := by
  have srcTy : Q016Identity.Typed [] castExample
      (.arr (streamCode higher) (.arr (src higher) (streamCode higher))) :=
    .lam rfl (.lam rfl (.app (.call (op false) (.call (op true) (.lam rfl (.var rfl rfl)))) (.var rfl rfl)))
  have one : Q016Identity.OneBody (streamBody higher) castExample := by
    intro slot mem
    simp [castExample,Client.slots] at mem
    rcases mem with rfl | rfl <;> rfl
  have hn : Q029NormalSpine.Normal (castExample.fill 0 2 slotIndex) := by
    simp [castExample,Client.fill,op,Q016Identity.operation,slotIndex,Q029NormalSpine.Normal]
  exact ⟨fun normal => normal.2.2 _ rfl,hn,normalFilling higher srcTy one hn⟩

end Control
end Problem5.Work.Q057SimpleStream
