import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q005Stream
import Problem5.Work.Q039LinearExpansion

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

/-- Scope counts the unary declarations available at the current position. -/
def Program.scoped : Program → Nat → Prop
  | .var i, k => i < k
  | .ident, _ => True
  | .comp f u, k => f.scoped k ∧ u.scoped k
  | .bind v b, k => v.scoped k ∧ b.scoped (k+1)

theorem effectTotal (m : Program) (h : m.scoped es.length) : ∃ e, m.effect es = some e := by
  induction m generalizing es with
  | var i => exact ⟨es[i]'h,List.getElem?_eq_getElem h⟩
  | ident => exact ⟨_,rfl⟩
  | comp f u hf hu =>
    obtain ⟨a,ha⟩ := hf h.1
    obtain ⟨b,hb⟩ := hu h.2
    exact ⟨a.after b,by simp [Program.effect, ha, hb]⟩
  | bind v b hv hb =>
    obtain ⟨a,ha⟩ := hv h.1
    obtain ⟨e,he⟩ := hb (es := a :: es) h.2
    exact ⟨e,by simp [Program.effect, ha, he]⟩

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

theorem stackAdd (n k : Nat) : stack n (stack k t) = stack (n+k) t := by
  induction n with
  | zero => simp [stack]
  | succ n ih => simp [Nat.succ_add,stack,ih]

theorem stackSub (n : Nat) (s : Nat → Ty) : (stack n t).subst s = stack n (t.subst s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stack,Ty.subst,ih]; rfl

private theorem stackRen (n : Nat) (r : Nat → Nat) : (stack n t).rename r = stack n (t.rename r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stack,Ty.rename,ih]; rfl

theorem schemeRen (e : Effect) (r : Nat → Nat) : (scheme e).rename r = scheme e := by
  simp only [scheme,Ty.rename,stackRen]; rfl

private theorem openAt (h : SystemF d g m (scheme e)) (p : Proper d t) :
    SystemF d g m (.arr (stack e.take t) (stack e.give t)) := by
  have opened := SystemF.inst h p
  simpa only [instantiate,Ty.subst,stackSub] using opened

def Entries (es : List Effect) (g : List Ty) (r : Nat → Nat) :=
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

private theorem supplyF (h : SystemF [] [D] m (.arr (scheme pushE) (.arr (scheme peelE) t))) :
    SystemF [] [] (supplied m) (.arr D t) := by
  have push : SystemF [] [D] Term.kestrel (scheme pushE) :=
    .gen (.lam (.var rfl) (.lam dProper (.var rfl (.var rfl))))
  have pop : SystemF [] [D] peel (scheme peelE) :=
    .gen (.lam (.arr dProper (.var rfl)) (.app (.var rfl (.arr dProper (.var rfl))) (.var rfl dProper)))
  exact .lam dProper (.app (.app h push) pop)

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
  exact supplyF h

/-- The literal beta-normal word, with no composition wrappers. True is peel. -/
def wordBody : List Bool → Term
  | [] => .var 0
  | rev :: w => .app (.var (if rev then 1 else 2)) (wordBody w)

def wordEffect : List Bool → Effect
  | [] => ⟨0,0⟩
  | rev :: w => (if rev then peelE else pushE).after (wordEffect w)

private theorem rawWord (w : List Bool) (tail : Proper d t)
    (x : SystemF d g (.var 0) (stack (wordEffect w).take t))
    (l : SystemF d g (.var 1) (scheme peelE)) (p : SystemF d g (.var 2) (scheme pushE)) :
    SystemF d g (wordBody w) (stack (wordEffect w).give t) := by
  induction w generalizing t with
  | nil => exact x
  | cons rev w ih =>
    let e := if rev then peelE else pushE
    let u := wordEffect w
    let lo := e.take - u.give
    let hi := u.give - e.take
    have mid : u.give + lo = e.take + hi := by dsimp [lo,hi]; omega
    change SystemF d g (.var 0) (stack (u.take + lo) t) at x
    change SystemF d g (.app (.var (if rev then 1 else 2)) (wordBody w)) (stack (e.give + hi) t)
    have arg := ih (stackProper lo tail) (by simpa only [stackAdd,u,lo] using x)
    have op : SystemF d g (.var (if rev then 1 else 2)) (scheme e) := by
      cases rev <;> first | exact p | exact l
    have call := openAt op (stackProper hi tail)
    rw [stackAdd, ← mid] at call
    simpa only [wordEffect,Effect.after,stackAdd] using call.app (by simpa only [stackAdd] using arg)

theorem literalWordAt (w : List Bool) (k : Nat) :
    SystemF [] [] (supplied (.lam (.lam (.lam (wordBody w))))) (.arr D (scheme ⟨(wordEffect w).take+k,(wordEffect w).give+k⟩)) := by
  have h : SystemF [] [D] (.lam (.lam (.lam (wordBody w))))
      (.arr (scheme pushE) (.arr (scheme peelE) (scheme ⟨(wordEffect w).take+k,(wordEffect w).give+k⟩))) := by
    apply SystemF.lam (schemeProper _)
    apply SystemF.lam (schemeProper _)
    apply SystemF.gen
    apply SystemF.lam (stackProper _ (.var rfl))
    have run := rawWord (g := [stack ((wordEffect w).take+k) (.var 0),scheme peelE,scheme pushE,D]) w (stackProper k (show Proper [.star] (.var 0) from .var rfl))
    simp only [stackAdd] at run
    exact run (.var rfl (stackProper _ (.var rfl))) (.var rfl (schemeProper _)) (.var rfl (schemeProper _))
  exact supplyF h

/-- The value of the word is discarded, but typing still reaches its operand. -/
def discardClient (w : List Bool) : Term :=
  .lam (.lam (.lam (.app (.lam (.var 1)) (wordBody w))))

/-- An erased run gets its actual intermediate type, with the seed shared by the result. -/
theorem discardTarget (w : List Bool) (k : Nat) :
    SystemF [] [] (supplied (discardClient w))
      (.arr D (scheme ⟨(wordEffect w).take+k,(wordEffect w).take+k⟩)) := by
  let depth := (wordEffect w).take+k
  let src := stack depth (.var 0)
  let dst := stack ((wordEffect w).give+k) (.var 0)
  have h : SystemF [] [D] (discardClient w)
      (.arr (scheme pushE) (.arr (scheme peelE) (scheme ⟨depth,depth⟩))) := by
    apply SystemF.lam (schemeProper _)
    apply SystemF.lam (schemeProper _)
    apply SystemF.gen
    apply SystemF.lam (stackProper _ (.var rfl))
    let ctx := [src,scheme peelE,scheme pushE,D]
    have run := rawWord (g := ctx) w (stackProper k (show Proper [.star] (.var 0) from .var rfl))
    simp only [stackAdd] at run
    have word : SystemF [.star] ctx (wordBody w) dst :=
      run (.var rfl (stackProper _ (.var rfl))) (.var rfl (schemeProper _)) (.var rfl (schemeProper _))
    exact .app (.lam (stackProper _ (.var rfl)) (.var rfl (stackProper _ (.var rfl)))) word
  exact supplyF h

/-- One type for every erased word, regardless of its demand: specialize the
    polymorphic seed at the required input, and return the original seed. -/
theorem discardUniform (w : List Bool) :
    SystemF [] [] (supplied (discardClient w)) (.arr D (.arr Q025UniversalDomains.bottom Q025UniversalDomains.bottom)) := by
  let b := Q025UniversalDomains.bottom
  have kb : Proper [] b := .all (.var rfl)
  apply supplyF
  apply SystemF.lam (schemeProper _)
  apply SystemF.lam (schemeProper _)
  apply SystemF.lam kb
  let ctx := [b,scheme peelE,scheme pushE,D]
  have x : SystemF [] ctx (.var 0) b := .var rfl kb
  have start : SystemF [] ctx (.var 0) (stack (wordEffect w).take b) :=
    .inst x (stackProper _ kb)
  have run := rawWord w kb start (.var rfl (schemeProper _)) (.var rfl (schemeProper _))
  exact .app (.lam (stackProper _ kb) (.var rfl kb)) run

def deepWord (n : Nat) := List.replicate n false ++ List.replicate n true

theorem deepEffect (n : Nat) : wordEffect (deepWord n) = ⟨n,n⟩ := by
  have peels (m : Nat) : wordEffect (List.replicate m true) = ⟨m,0⟩ := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,wordEffect,ih,Effect.after]
  have pushes (m : Nat) : wordEffect (List.replicate m false ++ List.replicate n true) = ⟨n,m⟩ := by
    induction m with
    | zero => simpa using peels n
    | succ m ih => simp [List.replicate_succ,wordEffect,ih,Effect.after,Nat.add_comm]
  exact pushes n

theorem deepTarget (n k : Nat) : SystemF [] [] (supplied (discardClient (deepWord n)))
    (.arr D (scheme ⟨n+k,n+k⟩)) := by
  simpa only [deepEffect] using discardTarget (deepWord n) k

end Target

open Q031FixedObserver (SimplyTyped)
open Q014Translation (SimpleTy)
abbrev o := SimpleTy.atom 0
abbrev endo := SimpleTy.arr o o
abbrev wordTy := SimpleTy.arr endo (.arr endo endo)

theorem discardSimple (w : List Bool) : SimplyTyped [] (discardClient w) wordTy := by
  have word : SimplyTyped [o,endo,endo] (wordBody w) o := by
    induction w with
    | nil => exact .var rfl
    | cons op w ih => cases op <;> exact .app (.var rfl) ih
  exact .lam (.lam (.lam (.app (.lam (.var rfl)) word)))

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

/-- Interpret the first ordinary base as the positive stream without changing the client. -/
theorem ordinarySource (h : SimplyTyped [] m t) : HasType g m (sourceTy t) :=
  replace h (fun _ _ loc => by simp at loc)

/-- The positive typing covers every ordinary client and every simple result, without a syntax filter. -/
theorem positive (h : SimplyTyped [] m (.arr endo (.arr endo t))) :
    HasType [] (supplied m) (.arr atom (sourceTy t)) := by
  have hm : HasType [atom] m (.arr step (.arr step (sourceTy t))) :=
    ordinarySource h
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

section Iterators
open Omega Q010

/-- A fixed reserve is present at both ends. The chosen variance swaps the two endpoints. -/
private def directed (rev : Bool) (a b : Ty) := if rev then Ty.arr b a else .arr a b
private def segment (rev : Bool) (pad : Nat) (f : Ty) (n : Nat) :=
  Ty.all .star (directed rev (stack pad (.var 0))
    (stack pad (iterTy (f.rename Nat.succ) (.var 0) n)))
private def iterStage (rev : Bool) (pad n : Nat) :=
  Ty.all unary (.arr (segment rev pad (.var 0) 1) (segment rev pad (.var 0) n))

private theorem iRen (f x : Ty) (n : Nat) (r : Nat → Nat) :
    (iterTy f x n).rename r = iterTy (f.rename r) (x.rename r) n := by
  induction n <;> simp_all [iterTy,Ty.rename]

private theorem iSub (f x : Ty) (n : Nat) (s : Nat → Ty) :
    (iterTy f x n).subst s = iterTy (f.subst s) (x.subst s) n := by
  induction n <;> simp_all [iterTy,Ty.subst]

private theorem iKind (hf : HasKind d f unary) (hx : HasKind d x .star) (n : Nat) :
    HasKind d (iterTy f x n) .star := by
  induction n with | zero => exact hx | succ _ ih => exact .app hf ih

private theorem sKind (n : Nat) (hx : HasKind d x .star) : HasKind d (stack n x) .star := by
  induction n with | zero => exact hx | succ _ ih => exact .arr (Q043ConsumerSets.kindOf dProper) ih

private theorem segVar (rev : Bool) (pad n : Nat) (loc : d[i]? = some unary) :
    HasKind d (segment rev pad (.var i) n) .star := by
  have kt := sKind pad (iKind (d := .star :: d) (.var (i := i+1) loc) (.var (i := 0) rfl) n)
  cases rev <;> exact .all (.arr (by first | exact kt | exact sKind pad (.var rfl))
    (by first | exact kt | exact sKind pad (.var rfl)))

private theorem stageKind' (rev : Bool) (pad n : Nat) : HasKind d (iterStage rev pad n) .star :=
  .all (.arr (segVar rev pad 1 rfl) (segVar rev pad n rfl))

private theorem segVarRen (rev : Bool) (pad n i : Nat) :
    (segment rev pad (.var i) n).rename Nat.succ = segment rev pad (.var (i+1)) n := by
  cases rev <;> simp [segment,directed,Ty.rename,stackRen,upRen]

private theorem stageRen (rev : Bool) (pad n : Nat) :
    (iterStage rev pad n).rename Nat.succ = iterStage rev pad n := by
  cases rev <;> simp [iterStage,segment,directed,Ty.rename,stackRen,upRen]

private theorem openStage (h : HasType d g t (iterStage rev pad n)) (f : HasKind d c unary) :
    HasType d g t (.arr (segment rev pad c 1) (segment rev pad c n)) := by
  have use := HasType.inst h f
  cases rev <;> simpa [iterStage,segment,directed,instantiate,Ty.subst,Ty.rename,stackSub,iSub,upRen,liftSub] using use

private theorem oneAt (h : HasType d g s (segment rev pad (.var i) 1)) (kx : HasKind d x .star) :
    HasType d g s (directed rev (stack pad x) (stack pad (.app (.var i) x))) := by
  have use := HasType.inst h kx
  cases rev <;> simpa [segment,directed,instantiate,Ty.subst,Ty.rename,stackSub,iterTy] using use

private theorem literalNumeral (rev : Bool) (pad n : Nat) :
    HasType d g (numeral n) (iterStage rev pad n) := by
  apply HasType.gen
  apply HasType.lam (segVar rev pad 1 rfl)
  apply HasType.gen
  simp only [List.map_cons,segVarRen]
  let ds := Kind.star :: unary :: d
  let atN := fun k => stack pad (iterTy (.var 1) (.var 0) k)
  have ki (k : Nat) : HasKind ds (iterTy (.var 1) (.var 0) k) .star :=
    iKind (.var rfl) (.var rfl) k
  cases rev with
  | false =>
    apply HasType.lam (sKind pad (.var rfl))
    let ctx := atN 0 :: segment false pad (.var 1) 1 :: (g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)
    have op : HasType ds ctx (.var 1) (segment false pad (.var 1) 1) := .var rfl (segVar _ _ _ rfl)
    have run (k : Nat) : HasType ds ctx (iterTerm (.var 1) (.var 0) k) (atN k) := by
      induction k with
      | zero => exact .var rfl (sKind pad (ki 0))
      | succ k ih => exact .app (oneAt op (ki k)) ih
    exact run n
  | true =>
    apply HasType.lam (sKind pad (ki n))
    let ctx := atN n :: segment true pad (.var 1) 1 :: (g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)
    have op : HasType ds ctx (.var 1) (segment true pad (.var 1) 1) := .var rfl (segVar _ _ _ rfl)
    have run (k j : Nat) (v : Term) (hv : HasType ds ctx v (atN (j+k))) :
        HasType ds ctx (iterTerm (.var 1) v k) (atN j) := by
      induction k generalizing j with
      | zero => exact hv
      | succ k ih =>
        have prev := ih (j+1) (by simpa only [Nat.add_assoc,Nat.add_comm 1 k] using hv)
        exact .app (oneAt op (ki j)) prev
    exact run n 0 (.var 0) (by simpa using
      (HasType.var (d := ds) (g := ctx) (i := 0) rfl (sKind pad (ki n))))

private theorem stackConv (n : Nat) (eq : Conv x y) : Conv (stack n x) (stack n y) := by
  induction n with | zero => exact eq | succ _ ih => exact .arr .refl ih

private abbrev power (i n : Nat) := Ty.abs .star (iterTy (.var (i+1)) (.var 0) n)

private theorem iAdd (f x : Ty) (m n : Nat) :
    iterTy f (iterTy f x m) n = iterTy f x (m+n) := by
  induction n <;> simp_all [iterTy]

private theorem powerIter (i n m : Nat) (x : Ty) :
    Conv (iterTy (power i n) x m) (iterTy (.var i) x (m*n)) := by
  induction m with
  | zero => simp [iterTy,Conv.refl]
  | succ m ih =>
    have beta := Conv.beta (k := .star) (b := iterTy (.var (i+1)) (.var 0) n)
      (a := iterTy (.var i) x (m*n))
    exact .trans (.app .refl ih) (by simpa [instantiate,iSub,iAdd,Ty.subst,Nat.succ_mul] using beta)

private theorem powerSegment (rev : Bool) (pad r n : Nat) :
    Conv (segment rev pad (power 0 r) n) (segment rev pad (.var 0) (n*r)) := by
  have eq := stackConv pad (powerIter 1 r n (.var 0))
  cases rev <;> apply Conv.all
  · apply Conv.arr .refl; simpa [power,Ty.rename,iRen,upRen] using eq
  · apply Conv.arr _ .refl; simpa [power,Ty.rename,iRen,upRen] using eq

/-- A Church numeral applied to another Church numeral at a possibly reversed, padded type constructor. -/
private theorem pairStage (rev : Bool) (pad m n : Nat) :
    HasType d g (.app (numeral m) (numeral n)) (iterStage rev pad (n^m)) := by
  apply HasType.app _ (literalNumeral rev pad n)
  apply HasType.lam (stageKind' rev pad n)
  apply HasType.gen
  simp only [List.map_cons,stageRen]
  apply HasType.lam (segVar rev pad 1 rfl)
  let ctx := segment rev pad (.var 0) 1 :: iterStage rev pad n :: g.map (Ty.rename Nat.succ)
  let ds := unary :: d
  have op : HasType ds ctx (.var 1) (iterStage rev pad n) := .var rfl (stageKind' ..)
  change HasType ds ctx (iterTerm (.var 1) (.var 0) m) (segment rev pad (.var 0) (n^m))
  induction m with
  | zero => exact .var rfl (segVar _ _ _ rfl)
  | succ k ih =>
    let z := n^k
    have kpow : HasKind ds (power 0 z) unary := .abs (iKind (.var rfl) (.var rfl) z)
    have cast : Conv (.arr (segment rev pad (power 0 z) 1) (segment rev pad (power 0 z) n))
        (.arr (segment rev pad (.var 0) z) (segment rev pad (.var 0) (n^(k+1)))) := by
      simpa [z,Nat.pow_succ,Nat.mul_comm] using Conv.arr (powerSegment rev pad z 1) (powerSegment rev pad z n)
    exact .app (.conv (openStage op kpow) cast (.arr (segVar _ _ _ rfl) (segVar _ _ _ rfl))) ih

private def addLayers (jump : Nat) := Ty.abs .star (stack jump (.var 0))
private theorem layerIter (jump n : Nat) (x : Ty) :
    Conv (iterTy (addLayers jump) x n) (stack (jump*n) x) := by
  induction n with
  | zero => simp [iterTy,stack,Conv.refl]
  | succ n ih =>
    have beta := Conv.beta (k := .star) (b := stack jump (.var 0)) (a := stack (jump*n) x)
    exact .trans (.app .refl ih) (by simpa [addLayers,instantiate,stackSub,Ty.subst,stackAdd,Nat.mul_succ,Nat.add_comm] using beta)

def endpoints (rev : Bool) (pad extra : Nat) : Effect :=
  if rev then ⟨pad+extra,pad⟩ else ⟨pad,pad+extra⟩

private theorem segLayers (rev : Bool) (pad jump n : Nat) :
    Conv (segment rev pad (addLayers jump) n) (scheme (endpoints rev pad (jump*n))) := by
  have eq := stackConv pad (layerIter jump n (.var 0))
  cases rev <;> apply Conv.all
  · apply Conv.arr .refl; simpa [endpoints,addLayers,Ty.rename,stackRen,upRen,stackAdd] using eq
  · apply Conv.arr _ .refl; simpa [endpoints,addLayers,Ty.rename,stackRen,upRen,stackAdd] using eq

/-- Direction, step size, and minimum reserve are independent of the two Church numerals. -/
theorem numeralEffects (rev : Bool) (pad jump m n : Nat) :
    HasType d g (.app (numeral m) (numeral n))
      (.arr (scheme (endpoints rev pad jump)) (scheme (endpoints rev pad (jump*(n^m))))) := by
  have op := openStage (pairStage (d := d) (g := g) rev pad m n)
    (f := show HasKind d (addLayers jump) unary from .abs (sKind jump (.var rfl)))
  have cast := Conv.arr (segLayers rev pad jump 1) (segLayers rev pad jump (n^m))
  exact .conv op (by simpa using cast) (.arr (Q043ConsumerSets.kindOf (schemeProper _))
    (Q043ConsumerSets.kindOf (schemeProper _)))

/-- The first numeral pair iterates the push; the second independently iterates the peel. -/
def pairedClient (m n i j : Nat) : Term :=
  let run := fun h k f => Term.app (.app (numeral h) (numeral k)) f
  .lam (.lam (.lam (.app (run i j (.var 1)) (.app (run m n (.var 2)) (.var 0)))))

private theorem numeralSimple (n : Nat) (a : SimpleTy) :
    SimplyTyped g (numeral n) (.arr (.arr a a) (.arr a a)) := by
  apply SimplyTyped.lam; apply SimplyTyped.lam
  induction n with | zero => exact .var rfl | succ _ ih => exact .app (.var rfl) ih

theorem pairedSimple (m n i j : Nat) : SimplyTyped [] (pairedClient m n i j) wordTy := by
  have run {g x} (h k : Nat) (op : SimplyTyped g x endo) :
      SimplyTyped g (.app (.app (numeral h) (numeral k)) x) endo :=
    .app (.app (numeralSimple h endo) (numeralSimple k o)) op
  exact .lam (.lam (.lam (.app (run i j (.var rfl)) (.app (run m n (.var rfl)) (.var rfl)))))

private theorem useScheme (op : HasType d g f (scheme e)) (kt : HasKind d t .star) :
    HasType d g f (.arr (stack e.take t) (stack e.give t)) := by
  simpa only [scheme,instantiate,Ty.subst,stackSub] using HasType.inst op kt

/-- Push first, then peel. Match their common middle height and allow any extra reserve. -/
theorem pairedTarget (m n i j extra : Nat) : HasType [] [] (supplied (pairedClient m n i j))
    (.arr D (scheme ⟨j^i-n^m+extra,n^m-j^i+extra⟩)) := by
  let g := [scheme peelE,scheme pushE,D]
  have q (h k : Nat) (rev : Bool) {s : Term} (d : List Kind) (ctx : List Ty)
      (atS : HasType d ctx s (scheme (endpoints rev 0 1))) :
      HasType d ctx (.app (.app (numeral h) (numeral k)) s) (scheme (endpoints rev 0 (k^h))) := by
    simpa only [Nat.one_mul] using HasType.app (numeralEffects rev 0 1 h k) atS
  have headProof : HasType [] [D] (pairedClient m n i j)
      (.arr (scheme pushE) (.arr (scheme peelE) (scheme ⟨j^i-n^m+extra,n^m-j^i+extra⟩))) := by
    apply HasType.lam (Q043ConsumerSets.kindOf (schemeProper _))
    apply HasType.lam (Q043ConsumerSets.kindOf (schemeProper _))
    apply HasType.gen
    simp only [List.map_cons,schemeRen,List.map_nil]
    apply HasType.lam (sKind (j^i-n^m+extra) (.var rfl))
    let ctx := stack (j^i-n^m+extra) (.var 0) :: g
    have p : HasType [.star] ctx (.var 2) (scheme pushE) := .var rfl (Q043ConsumerSets.kindOf (schemeProper _))
    have l : HasType [.star] ctx (.var 1) (scheme peelE) := .var rfl (Q043ConsumerSets.kindOf (schemeProper _))
    have f := useScheme (q m n false _ _ p) (sKind (j^i-n^m+extra) (HasKind.var (i := 0) rfl))
    have h := useScheme (q i j true _ _ l) (sKind (n^m-j^i+extra) (HasKind.var (i := 0) rfl))
    simp only [endpoints,if_false,Bool.false_eq_true,if_true,Nat.zero_add,stackAdd] at f h
    have middle : n^m + (j^i-n^m+extra) = j^i + (n^m-j^i+extra) := by omega
    rw [middle] at f
    exact .app h (.app f (.var rfl (sKind _ (.var rfl))))
  have p : HasType [] [D] Term.kestrel (scheme pushE) :=
    .gen (.lam (.var rfl) (.lam (Q043ConsumerSets.kindOf dProper) (.var rfl (.var rfl))))
  have l : HasType [] [D] peel (scheme peelE) :=
    .gen (.lam (.arr (Q043ConsumerSets.kindOf dProper) (.var rfl)) (.app
      (.var rfl (.arr (Q043ConsumerSets.kindOf dProper) (.var rfl))) (.var rfl (Q043ConsumerSets.kindOf dProper))))
  exact .lam (Q043ConsumerSets.kindOf dProper) (.app (.app headProof p) l)

end Iterators

/-- The two supplied head contractions leave 22K literally under the lambdas;
    neither iterator nor push/peel is evaluated. -/
def exposed : Term :=
  .lam (.lam (.app (.app (.app (Q010.numeral 1) (Q010.numeral 1)) (.lam (.app (.var 0) (.var 2))))
    (.app Term.twoTwoK (.var 0))))

theorem expose22K : Q001Basis.Steps (supplied (pairedClient 2 2 1 1)) exposed := by
  apply Q001Basis.lamSteps
  exact .next (.left Q013.Beta.root) (.next Q013.Beta.root .refl)

/-- Any term property closed under beta and under taking lambda bodies and application
    children inherits the published 22K obstruction at this literal two-operator client. -/
theorem boundary {S : Term → Prop} (red : ∀ {x y}, Q013.Beta x y → S x → S y)
    (lam : ∀ {b}, S (.lam b) → S b) (fn : ∀ {f u}, S (.app f u) → S f)
    (arg : ∀ {f u}, S (.app f u) → S u) (excluded : ¬ S Term.twoTwoK) :
    ¬ S (supplied (pairedClient 2 2 1 1)) := by
  have keep {x y} (h : Q001Basis.Steps x y) (hx : S x) : S y := by
    induction h with | refl => exact hx | next st _ ih => exact ih (red st hx)
  exact fun h => excluded (fn (arg (lam (lam (keep expose22K h)))))

/-- Re-insert any finite number of linear redexes or Q039-safe erased arguments,
    even under higher-order binders inside the client, at the same supplied type. -/
theorem expandedClient (steps : Relation.TransGen Q039LinearExpansion.Step h h')
    (typed : Omega.HasType d g (supplied h') t) : Omega.HasType d g (supplied h) t := by
  induction steps with
  | single step => exact Q039LinearExpansion.compatibleExpansion typed (.lam (.left (.left step)))
  | tail _ step ih => exact ih (Q039LinearExpansion.compatibleExpansion typed (.lam (.left (.left step))))


namespace Shared
open Omega

/-- B = λf g z.(f (f g)) (g z). -/
def callback : Term := .lam (.lam (.lam
  (.app (.app (.var 2) (.app (.var 2) (.var 1))) (.app (.var 1) (.var 0)))))

private def post (i : Nat) : Term := .lam (.lam (.app (.var (i+2)) (.app (.var 1) (.var 0))))

/-- W = λp l x.(λd.(d U (d V p)) x) B, U g z = p (g z), V g z = l (g z). -/
def subject : Term :=
  let inner := Term.app (.app (.var 0) (post 2)) (.var 3)
  .lam (.lam (.lam (.app (.lam (.app (.app (.app (.var 0) (post 3)) inner) (.var 1))) callback)))

private abbrev binary := Kind.arr .star (.arr .star .star)
private abbrev h (a : Ty) := Ty.arr D a
private abbrev Family := Nat → Ty → Ty → Ty
private def constructor (i : Nat) : Family := fun depth x y => .app (.app (.var (i+depth)) x) y
private def first : Family := fun _ x _ => x
private def second : Family := fun _ _ y => y

private def postTy (c : Family) : Ty := .all .star (.all .star (.all .star
  (.arr (.arr (.var 2) (c 3 (h (.var 1)) (.var 0))) (.arr (.var 2) (c 3 (.var 1) (h (.var 0)))))))
private def seedTy (c : Family) : Ty := .all .star (.all .star
  (.arr (c 2 (.var 1) (.var 0)) (c 2 (h (.var 1)) (.var 0))))
private def outTy (c : Family) : Ty := .all .star (.all .star
  (.arr (c 2 (.var 1) (.var 0)) (c 2 (.var 1) (h (h (.var 0))))))
private def method (c : Family) : Ty := .arr (postTy c) (.arr (seedTy c) (outTy c))

/-- The one declaration assigned to d, generalizing a proper-type-valued binary constructor. -/
def sharedType : Ty := .all binary (method (constructor 0))

local macro "kind_check" : tactic =>
  `(tactic| repeat' first | exact HasKind.var rfl | apply HasKind.all | apply HasKind.arr
                          | apply HasKind.abs | apply HasKind.app)

theorem callbackTyping : HasType d g callback sharedType := by
  apply HasType.gen
  apply HasType.lam (by kind_check)
  apply HasType.lam (by kind_check)
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam (by kind_check)
  let ks := Kind.star :: .star :: binary :: d
  let c := constructor 2 0
  let x := Ty.var 1
  let y := Ty.var 0
  let seed := c (h x) y
  let ctx := c x y :: seedTy (constructor 2) :: postTy (constructor 2) ::
    ((g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)
  have kx : HasKind ks x .star := .var rfl
  have ky : HasKind ks y .star := .var rfl
  have khx : HasKind ks (h x) .star := by kind_check
  have khy : HasKind ks (h y) .star := by kind_check
  have atSeed : HasKind ks seed .star := by kind_check
  have z : HasType ks ctx (.var 0) (c x y) := .var rfl (by kind_check)
  have op : HasType ks ctx (.var 2) (postTy (constructor 2)) := .var rfl (by kind_check)
  have sg : HasType ks ctx (.var 1) (seedTy (constructor 2)) := .var rfl (by kind_check)
  have left := ((op.inst atSeed).inst khx).inst ky
  have right := ((op.inst atSeed).inst kx).inst khy
  exact .app (.app right (.app left ((sg.inst khx).inst ky))) (.app ((sg.inst kx).inst ky) z)

private abbrev leftProj := Ty.abs .star (.abs .star (.var 1))
private abbrev rightProj := Ty.abs .star (.abs .star (.var 0))

local macro "project_type" : tactic =>
  `(tactic| repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr
                          | exact Conv.trans (.app .beta .refl) .beta)

private theorem innerMethod (v : HasType d g m sharedType) : HasType d g m (method first) := by
  have arg : HasKind d leftProj binary := by kind_check
  exact .conv (v.inst arg) (by project_type) (by kind_check)

private theorem outerMethod (v : HasType d g m sharedType) : HasType d g m (method second) := by
  have arg : HasKind d rightProj binary := by kind_check
  exact .conv (v.inst arg) (by project_type) (by kind_check)

private abbrev up (g : List Ty) := g.map (Ty.rename Nat.succ)

private theorem peelPost (atL : g[i]? = some (scheme peelE)) :
    HasType d g (post i) (postTy first) := by
  apply HasType.gen; apply HasType.gen; apply HasType.gen
  apply HasType.lam (by kind_check); apply HasType.lam (by kind_check)
  let ks := Kind.star :: .star :: .star :: d
  let ctx := Ty.var 2 :: .arr (.var 2) (h (.var 1)) :: up (up (up g))
  have op : HasType ks ctx (.var (i+2)) (scheme peelE) :=
    .var (by simp [ctx,up,List.getElem?_map,atL,schemeRen]) (by kind_check)
  have x : HasKind ks (.var 1) .star := .var rfl
  exact .app (op.inst x) (.app (.var rfl (by kind_check)) (.var rfl (by kind_check)))

private theorem pushPost (atP : g[i]? = some (scheme pushE)) :
    HasType d g (post i) (postTy second) := by
  apply HasType.gen; apply HasType.gen; apply HasType.gen
  apply HasType.lam (by kind_check); apply HasType.lam (by kind_check)
  let ks := Kind.star :: .star :: .star :: d
  let ctx := Ty.var 2 :: .arr (.var 2) (.var 0) :: up (up (up g))
  have op : HasType ks ctx (.var (i+2)) (scheme pushE) :=
    .var (by simp [ctx,up,List.getElem?_map,atP,schemeRen]) (by kind_check)
  have y : HasKind ks (.var 0) .star := .var rfl
  exact .app (op.inst y) (.app (.var rfl (by kind_check)) (.var rfl (by kind_check)))

private theorem firstSeed (atP : g[i]? = some (scheme pushE)) :
    HasType d g (.var i) (seedTy first) := by
  apply HasType.gen; apply HasType.gen
  have op : HasType (.star :: .star :: d) (up (up g)) (.var i) (scheme pushE) :=
    .var (by simp [up,List.getElem?_map,atP,schemeRen]) (by kind_check)
  exact .inst op (show HasKind (.star :: .star :: d) (.var 1) .star from .var rfl)

private def innerCall : Term := .app (.app (.var 0) (post 2)) (.var 3)

private theorem innerResult (atD : g[0]? = some sharedType)
    (atL : g[2]? = some (scheme peelE)) (atP : g[3]? = some (scheme pushE)) :
    HasType d g innerCall (outTy first) := by
  have v : HasType d g (.var 0) sharedType := .var atD (by kind_check)
  exact .app (.app (innerMethod v) (peelPost atL)) (firstSeed atP)

private theorem innerSeed (atD : g[0]? = some sharedType)
    (atL : g[2]? = some (scheme peelE)) (atP : g[3]? = some (scheme pushE)) :
    HasType d g innerCall (seedTy second) := by
  apply HasType.gen; apply HasType.gen
  have loc : (up (up g))[0]? = some sharedType := by simp [up,List.getElem?_map,atD]; rfl
  have w := innerResult (d := .star :: .star :: d) loc
    (by simp [up,List.getElem?_map,atL,schemeRen]) (by simp [up,List.getElem?_map,atP,schemeRen])
  have y : HasKind (.star :: .star :: d) (.var 0) .star := .var rfl
  exact (w.inst y).inst y

/-- Both calls look up the same d. The outer one consumes the output of the inner one. -/
theorem sharedTarget : HasType [] [] (supplied subject) (.arr D (scheme ⟨0,2⟩)) := by
  have headTerm : HasType [] [D] subject (.arr (scheme pushE) (.arr (scheme peelE) (scheme ⟨0,2⟩))) := by
    apply HasType.lam (by kind_check); apply HasType.lam (by kind_check)
    apply HasType.gen; apply HasType.lam (by kind_check)
    apply HasType.app _ callbackTyping
    apply HasType.lam (by kind_check)
    let ctx := [sharedType,Ty.var 0,scheme peelE,scheme pushE,D]
    have v : HasType [.star] ctx (.var 0) sharedType := .var rfl (by kind_check)
    have res := HasType.app (HasType.app (outerMethod v) (pushPost (i:=3) rfl)) (innerSeed rfl rfl rfl)
    have x : HasKind [.star] (.var 0) .star := .var rfl
    exact .app ((res.inst x).inst x) (.var rfl x)
  have p : Q043ConsumerSets.SystemF [] [D] Term.kestrel (scheme pushE) :=
    .gen (.lam (.var rfl) (.lam dProper (.var rfl (.var rfl))))
  have l : Q043ConsumerSets.SystemF [] [D] peel (scheme peelE) :=
    .gen (.lam (.arr dProper (.var rfl)) (.app (.var rfl (.arr dProper (.var rfl))) (.var rfl dProper)))
  exact .lam (by kind_check) (.app (.app headTerm (Q043ConsumerSets.embed p)) (Q043ConsumerSets.embed l))

theorem subjectSimple : SimplyTyped [] subject wordTy := by
  let update := SimpleTy.arr endo endo
  have cb {g : List SimpleTy} : SimplyTyped g callback (.arr update (.arr endo endo)) :=
    .lam (.lam (.lam (.app (.app (.var rfl) (.app (.var rfl) (.var rfl))) (.app (.var rfl) (.var rfl)))))
  have postAt {ctx : List SimpleTy} {i : Nat} (loc : ctx[i]? = some endo) :
      SimplyTyped ctx (post i) update :=
    .lam (.lam (.app (.var (by simpa using loc)) (.app (.var rfl) (.var rfl))))
  apply SimplyTyped.lam; apply SimplyTyped.lam; apply SimplyTyped.lam
  apply SimplyTyped.app _ cb
  apply SimplyTyped.lam
  exact .app (.app (.app (.var rfl) (postAt (i:=3) rfl))
    (.app (.app (.var rfl) (postAt (i:=2) rfl)) (.var rfl))) (.var rfl)

theorem sharedPositive : Positive.HasType [] (supplied subject) (.arr atom step) := positive subjectSimple

end Shared
end Problem5.Work.Q055PushPeel
