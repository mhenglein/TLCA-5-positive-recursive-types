import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q005Stream

namespace Problem5.Work.Q055PushPeel

/-- Unary operators, composition (outer after inner), and nonrecursive let of a unary operator. -/
inductive Program where
  | var (i : Nat)
  | ident
  | comp (outer inner : Program)
  | bind (value body : Program)

def Program.emit : Program → (Nat → Nat) → Term
  | .var i, r => .var (r i)
  | .ident, _ => Term.identity
  | .comp f u, r => .lam (.app (f.emit (Nat.succ ∘ r)) (.app (u.emit (Nat.succ ∘ r)) (.var 0)))
  | .bind val body, r => .app (.lam (body.emit (upRen r))) (val.emit r)

structure Effect where
  take : Nat
  give : Nat
  deriving DecidableEq, Repr

def Effect.after (f u : Effect) : Effect :=
  ⟨u.take + (f.take - u.give), f.give + (u.give - f.take)⟩

def Program.effect : Program → List Effect → Option Effect
  | .var i, g => g[i]?
  | .ident, _ => some ⟨0,0⟩
  | .comp f u, g => return (← f.effect g).after (← u.effect g)
  | .bind val body, g => do body.effect ((← val.effect g) :: g)

abbrev pushE : Effect := ⟨0,1⟩
abbrev peelE : Effect := ⟨1,0⟩

def client (p : Program) : Term := .lam (.lam (p.emit id))
def peel : Term := .lam (.app (.var 0) (.var 1))
def supplied (h : Term) : Term := .lam (.app (.app h Term.kestrel) peel)

section Target
open Omega Q043ConsumerSets

/-- An inhabited, closed choice for the type of the outer a. -/
abbrev D := Ty.all .star (.arr (.var 0) (.var 0))
def stack : Nat → Ty → Ty
  | 0, x => x
  | n+1, x => .arr D (stack n x)

def scheme (s : Effect) := Ty.all .star (.arr (stack s.take (.var 0)) (stack s.give (.var 0)))

private theorem dProper : Proper d D := .all (.arr (.var rfl) (.var rfl))
private theorem stackProper (n : Nat) (p : Proper d t) : Proper d (stack n t) := by
  induction n with
  | zero => exact p
  | succ n ih => exact .arr dProper ih

theorem schemeProper (e : Effect) : Proper d (scheme e) :=
  .all (.arr (stackProper _ (.var rfl)) (stackProper _ (.var rfl)))

private theorem stackAdd (n k : Nat) : stack n (stack k t) = stack (n+k) t := by
  induction n with
  | zero => simp [stack]
  | succ n ih => simp [Nat.succ_add,stack,ih]

private theorem stackSub (n : Nat) (s : Nat → Ty) : (stack n t).subst s = stack n (t.subst s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stack,Ty.subst,ih]; rfl

private theorem stackRen (n : Nat) (r : Nat → Nat) : (stack n t).rename r = stack n (t.rename r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stack,Ty.rename,ih]; rfl

private theorem schemeRen (e : Effect) (r : Nat → Nat) : (scheme e).rename r = scheme e := by
  simp only [scheme,Ty.rename,stackRen]; rfl

private theorem openAt (h : SystemF d g m (scheme e)) (p : Proper d t) :
    SystemF d g m (.arr (stack e.take t) (stack e.give t)) := by
  have opened := SystemF.inst h p
  simpa only [instantiate,Ty.subst,stackSub] using opened

private def Entries (es : List Effect) (g : List Ty) (r : Nat → Nat) :=
  ∀ (i : Nat) e, es[i]? = some e → g[r i]? = some (scheme e)

private theorem liftEntries (h : Entries es g r) :
    Entries es (t :: g.map (Ty.rename Nat.succ)) (Nat.succ ∘ r) := by
  intro i e loc
  simp [h i e loc,schemeRen]

private theorem bindEntries (h : Entries es g r) (v : Effect) :
    Entries (v :: es) (scheme v :: g) (upRen r) := by
  intro i e loc
  cases i with
  | zero => cases loc; rfl
  | succ i => exact h _ _ loc

/-- One polymorphic stack-effect declaration per variable; composition pads both sides of its middle. -/
theorem targetProgram (m : Program) (ok : m.effect es = some e) (env : Entries es g r) :
    SystemF d g (m.emit r) (scheme e) := by
  induction m generalizing es e g r d with
  | var i => exact .var (env _ _ ok) (schemeProper _)
  | ident =>
    cases ok
    exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  | bind val body hv hb =>
    obtain ⟨v,atV,atB⟩ := Option.bind_eq_some_iff.mp ok
    exact .app (.lam (schemeProper v) (hb atB (bindEntries env v))) (hv atV env)
  | comp f u hf hu =>
    obtain ⟨fe,ef,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ue,eu,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    let t := Ty.var 0
    let lo := fe.take - ue.give
    let hi := ue.give - fe.take
    let ctx := stack (ue.take + lo) t :: g.map (Ty.rename Nat.succ)
    have k : Proper (.star :: d) t := .var rfl
    have u' := openAt (hu (d := .star :: d) (g := ctx) eu (liftEntries env)) (stackProper lo k)
    have f' := openAt (hf (d := .star :: d) (g := ctx) ef (liftEntries env)) (stackProper hi k)
    simp only [stackAdd] at f' u'
    have mid : ue.give + lo = fe.take + hi := by dsimp [lo,hi]; omega
    rw [← mid] at f'
    exact .gen (.lam (stackProper _ k) (.app f' (.app u' (.var rfl (stackProper _ k)))))

theorem suppliedProgram (ok : m.effect [peelE,pushE] = some e) :
    SystemF [] [] (supplied (client m)) (.arr D (scheme e)) := by
  have env : Entries [peelE,pushE] [scheme peelE,scheme pushE,D] id := by
    intro i x loc
    cases i with
    | zero => cases loc; rfl
    | succ i => cases i with
      | zero => cases loc; rfl
      | succ i => simp at loc
  have h : SystemF [] [D] (client m) (.arr (scheme pushE) (.arr (scheme peelE) (scheme e))) :=
    .lam (schemeProper _) (.lam (schemeProper _) (targetProgram m ok env))
  have push : SystemF [] [D] Term.kestrel (scheme pushE) :=
    .gen (.lam (.var rfl) (.lam dProper (.var rfl (.var rfl))))
  have pop : SystemF [] [D] peel (scheme peelE) :=
    .gen (.lam (.arr dProper (.var rfl)) (.app (.var rfl (.arr dProper (.var rfl))) (.var rfl dProper)))
  exact .lam dProper (.app (.app h push) pop)

end Target

open Q031FixedObserver (SimplyTyped)
open Q014Translation (SimpleTy)
abbrev o := SimpleTy.atom 0
abbrev endo := SimpleTy.arr o o
abbrev wordTy := SimpleTy.arr endo (.arr endo endo)

private theorem programSimple (m : Program) (ok : m.effect es = some e)
    (env : ∀ (i : Nat) x, es[i]? = some x → g[r i]? = some endo) :
    SimplyTyped g (m.emit r) endo := by
  induction m generalizing es e g r with
  | var => exact .var (env _ _ ok)
  | ident => exact .lam (.var rfl)
  | comp f u hf hu =>
    obtain ⟨fe,ef,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ue,eu,_⟩ := Option.bind_eq_some_iff.mp rest
    apply SimplyTyped.lam
    have ext (i : Nat) x (h : es[i]? = some x) :
        (o :: g)[(Nat.succ ∘ r) i]? = some endo := env _ _ h
    exact .app (hf ef ext) (.app (hu eu ext) (.var rfl))
  | bind val body hv hb =>
    obtain ⟨v,ev,eb⟩ := Option.bind_eq_some_iff.mp ok
    apply SimplyTyped.app _ (hv ev env)
    apply SimplyTyped.lam
    apply hb eb
    intro i x loc
    cases i with
    | zero => rfl
    | succ i => exact env _ _ loc

theorem clientSimple (ok : m.effect [peelE,pushE] = some e) : SimplyTyped [] (client m) wordTy := by
  apply SimplyTyped.lam; apply SimplyTyped.lam; apply programSimple m ok
  intro i x loc
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => simp at loc

section Source
open Positive

abbrev atom := Ty.var 0
abbrev R := Ty.mu (.arr (.var 1) (.var 0))
abbrev step := Ty.arr R R

def sourceTy : SimpleTy → Ty
  | .atom 0 => R
  | .atom (n+1) => .var (n+1)
  | .arr a b => .arr (sourceTy a) (sourceTy b)

private theorem srcValid (a : SimpleTy) : valid (sourceTy a) = true := by
  induction a with
  | atom i => cases i <;> rfl
  | arr _ _ ha hb => simp [sourceTy,valid,ha,hb]

private theorem replace (h : SimplyTyped g m t) (env : ∀ (i : Nat) a, g[i]? = some a → g'[i]? = some (sourceTy a)) :
    HasType g' m (sourceTy t) := by
  induction h generalizing g' with
  | var loc => exact .var (env _ _ loc) (srcValid _)
  | app _ _ hf hu => exact .app (hf env) (hu env)
  | lam _ ih =>
    apply HasType.lam (srcValid _)
    apply ih
    intro i b loc
    cases i with
    | zero => cases loc; rfl
    | succ i => exact env _ _ loc

/-- The positive typing covers every ordinary client and every simple result, without a syntax filter. -/
theorem positive (h : SimplyTyped [] m (.arr endo (.arr endo t))) :
    HasType [] (supplied m) (.arr atom (sourceTy t)) := by
  have hm : HasType [atom] m (.arr step (.arr step (sourceTy t))) :=
    replace h (fun i a impossible => by simp at impossible)
  have push : HasType [atom] Term.kestrel step :=
    .lam rfl (.fold rfl (.lam rfl (.var rfl rfl)))
  have pop : HasType [atom] peel step :=
    .lam rfl (.app (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)) (.var rfl rfl))
  exact .lam rfl (.app (.app hm push) pop)

end Source
/-- Each doubling retains a literal non-linear beta redex with its supplied operator used twice. -/
def doubled (p : Program) : Nat → Program
  | 0 => p
  | n+1 => .bind (doubled p n) (.comp (.var 0) (.var 0))

private theorem doubledPush (n : Nat) :
    (doubled (.var 1) n).effect [peelE,pushE] = some ⟨0,2^n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [doubled,Program.effect,ih,Effect.after,Nat.pow_succ,Nat.mul_two]

private theorem doubledPeel (n : Nat) :
    (doubled (.var 0) n).effect [peelE,pushE] = some ⟨2^n,0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [doubled,Program.effect,ih,Effect.after,Nat.pow_succ,Nat.mul_two]

def buffer (n : Nat) := Program.comp (doubled (.var 1) n) (doubled (.var 0) n)

theorem bufferEffect (n : Nat) : (buffer n).effect [peelE,pushE] = some ⟨2^n,2^n⟩ := by
  simp [buffer,Program.effect,doubledPush,doubledPeel,Effect.after]

theorem bufferTarget (n : Nat) :
    Q043ConsumerSets.SystemF [] [] (supplied (client (buffer n))) (.arr D (scheme ⟨2^n,2^n⟩)) :=
  suppliedProgram (bufferEffect n)

end Problem5.Work.Q055PushPeel
