import Problem5.Work.Q023Normalization
import Problem5.Work.Q012Clients

namespace Problem5.Work.Q018JointObserver
open Omega Q013 Q001Basis

/-- The shared precomposition callback λf k r.k (f (f r)). -/
def twiceCallback : Term := .lam (.lam (.lam
  (.app (.var 1) (.app (.var 2) (.app (.var 2) (.var 0))))))

/-- The count indices are in the context inside λd,λx,λa (nearest first). -/
private def countsBody (outer inner : Nat) : Term :=
  let peel := Term.lam (.app (.var 0) (.var 3))
  let step := fun f => Term.app (.var 0) f
  let inside := Term.app (.app (.var inner) (step peel)) Term.identity
  .lam (.lam (.app (.lam (.app (.app (.app (.var outer) (step Term.kestrel)) inside) (.var 1)))
    twiceCallback))

def joint : Term := .lam (countsBody 3 3)
def split : Term := .lam (.lam (countsBody 4 3))

/-- Pull a typing back along a term-variable renaming, even if it identifies
    several free occurrences. Context entries at each preimage must agree. -/
theorem unshare {m : Term} (typed : HasType d g m a)
    {r : Nat → Nat} {n : Term} (shape : m = renameTerm r n)
    (ctx : ∀ i, g'[i]? = g[r i]?) : HasType d g' n a := by
  induction typed generalizing r n g' with
  | var atI ka =>
    cases n <;> cases shape
    exact .var ((ctx _).trans atI) ka
  | lam ka _ ih =>
    cases n <;> cases shape
    apply HasType.lam ka
    apply ih rfl
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ctx i
  | app _ _ ihf ihx =>
    cases n <;> cases shape
    exact .app (ihf rfl ctx) (ihx rfl ctx)
  | gen _ ih =>
    apply HasType.gen
    apply ih shape
    intro i
    simp only [List.getElem?_map, ctx]
  | inst _ k ih => exact .inst (ih shape ctx) k
  | conv _ e k ih => exact .conv (ih shape ctx) e k

private def mergeCounts : Nat → Nat
  | 0 => 0
  | i+1 => i

/-- Any exact input arrow for J supplies the mixed client at the same two
    domains and the same result, independently of chosen constructor instances. -/
theorem splitAtSameArrow (ku : HasKind d u .star)
    (h : HasType d [] joint (.arr u t)) : HasType d [] split (.arr u (.arr u t)) := by
  have hj : HasType d [u] joint (.arr u t) :=
    restrictTerm (n := 0) h (by simp [joint,countsBody,twiceCallback,Term.kestrel,Term.identity,InScope]) (by omega)
  have applied := HasType.app hj (HasType.var (i := 0) rfl ku)
  have good : Q015Reduction.Good d [u] := by
    intro i b e
    cases i with
    | zero => simpa using (Option.some.inj e ▸ ku)
    | succ i => simp at e
  have body : HasType d [u] (countsBody 3 3) t :=
    Q015Reduction.subjectReduction applied good (Beta.root (b := countsBody 3 3) (a := .var 0))
  apply HasType.lam ku (HasType.lam ku ?_)
  apply unshare body (r := mergeCounts) rfl
  intro i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private abbrev q := Positive.Ty.var 0
private abbrev recBody := Positive.Ty.arr (.var 1) (.var 0)
private abbrev stream := Positive.Ty.mu recBody
private abbrev e := Positive.Ty.arr stream stream
private abbrev update := Positive.Ty.arr e e
private abbrev callback := Positive.Ty.arr e update
private abbrev count := Positive.Ty.arr update update

/-- Source typing on the literal graph's single marked output cycle. -/
theorem jointSource :
    Positive.HasType [] joint (.arr count (.arr q (.arr stream stream))) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  have hd : Positive.HasType [stream,q,count] twiceCallback callback :=
    .lam rfl (.lam rfl (.lam rfl (.app (.var rfl rfl)
      (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl))))))
  let ctx := [callback,stream,q,count]
  have k : Positive.HasType ctx Term.kestrel e :=
    .lam rfl (.fold (b := recBody) rfl (.lam rfl (.var rfl rfl)))
  have l : Positive.HasType ctx (.lam (.app (.var 0) (.var 3))) e :=
    .lam rfl (.app (.unfold (b := recBody) (.var rfl rfl)) (.var rfl rfl))
  have n : Positive.HasType ctx (.var 3) count := .var rfl rfl
  have d : Positive.HasType ctx (.var 0) callback := .var rfl rfl
  have i : Positive.HasType ctx Term.identity e := .lam rfl (.var rfl rfl)
  exact .app (.lam rfl (.app (.app (.app n (.app d k)) (.app (.app n (.app d l)) i)) (.var rfl rfl))) hd

section Target
/- Q018Successor's certificate replay and named-binder builders are module-private.
   The same scoped checker here produces actual Omega.HasType proofs. -/
private inductive Script where
  | var (i : Nat)
  | lam (a : Ty) (body : Script)
  | app (f x : Script)
  | gen (k : Kind) (body : Script)
  | inst (f : Script) (a : Ty)

private def Script.erase : Script → Term
  | .var i => .var i
  | .lam _ b => .lam b.erase
  | .app f x => .app f.erase x.erase
  | .gen _ b | .inst b _ => b.erase

private def kindOf (d : List Kind) : (t : Ty) → Option {k // HasKind d t k}
  | .var i => match h : d[i]? with
    | some k => some ⟨k, .var h⟩
    | none => none
  | .arr a b => do
    let ⟨.star, ka⟩ ← kindOf d a | none
    let ⟨.star, kb⟩ ← kindOf d b | none
    return ⟨.star, .arr ka kb⟩
  | .app f a => do
    let ⟨.arr k j, kf⟩ ← kindOf d f | none
    let ⟨l, ka⟩ ← kindOf d a
    if h : l = k then return ⟨j, .app kf (h ▸ ka)⟩ else none
  | .all k b => do
    let ⟨.star, kb⟩ ← kindOf (k :: d) b | none
    return ⟨.star, .all kb⟩
  | .abs k b => do
    let ⟨j, kb⟩ ← kindOf (k :: d) b
    return ⟨.arr k j, .abs kb⟩

private def normal (fuel : Nat) (t : Ty) : {u // Conv t u} :=
  match fuel with
  | 0 => ⟨t, .refl⟩
  | n+1 => match t with
    | .var i => ⟨.var i, .refl⟩
    | .arr a b => ⟨_, .arr (normal n a).2 (normal n b).2⟩
    | .all _ b => ⟨_, .all (normal n b).2⟩
    | .abs _ b => ⟨_, .abs (normal n b).2⟩
    | .app f x =>
      match normal n f with
      | ⟨.abs _ b, hf⟩ =>
        let hx := normal n x
        let out := normal n (instantiate b hx.1)
        ⟨out.1, .trans (.app hf hx.2) (.trans .beta out.2)⟩
      | ⟨u, hf⟩ => let x' := normal n x; ⟨.app u x'.1, .app hf x'.2⟩

private def proper (d : List Kind) (a : Ty) : Option (PLift (HasKind d a .star)) := do
  let ⟨.star,h⟩ ← kindOf d a | none
  return ⟨h⟩

private def matchType (h : HasType d g m a) (b : Ty) : Option (PLift (HasType d g m b)) := do
  let ⟨kb⟩ ← proper d b
  let na := normal 32 a
  let nb := normal 32 b
  if eq : na.1 = nb.1 then
    return ⟨.conv h (.trans na.2 (eq ▸ nb.2.sym)) kb⟩
  else none

private def check (d : List Kind) (g : List Ty) :
    (s : Script) → Option {a // HasType d g s.erase a}
  | .var i => match h : g[i]? with
    | some a => do
      let ⟨ka⟩ ← proper d a
      return ⟨a, .var h ka⟩
    | none => none
  | .lam a b => do
    let ⟨ka⟩ ← proper d a
    let ⟨_, hb⟩ ← check d (a :: g) b
    return ⟨_, .lam ka hb⟩
  | .gen k b => do
    let ⟨_, hb⟩ ← check (k :: d) (g.map (Ty.rename Nat.succ)) b
    return ⟨_, .gen hb⟩
  | .app f x => do
    let ⟨ft,hf⟩ ← check d g f
    let ⟨.arr a b, conv⟩ := normal 32 ft | none
    let ⟨kf⟩ ← proper d (.arr a b)
    let ⟨_,hx⟩ ← check d g x
    let ⟨arg⟩ ← matchType hx a
    return ⟨b, .app (.conv hf conv kf) arg⟩
  | .inst f x => do
    let ⟨ft, hf⟩ ← check d g f
    let ⟨.all k b, conv⟩ := normal 32 ft | none
    let ⟨kf⟩ ← proper d (.all k b)
    let ⟨j,kx⟩ ← kindOf d x
    if eq : j = k then return ⟨_, .inst (.conv hf conv kf) (eq ▸ kx)⟩ else none

/- Binder builders use introduction depths so the certificates below are readable
   with named variables. Their output uses the repository's de Bruijn indices. -/
private abbrev T := Nat → Ty
private def tv (introduced : Nat) : T := fun depth => .var (depth-introduced-1)
private def arrow (a b : T) : T := fun d => .arr (a d) (b d)
private def tap (f a : T) : T := fun d => .app (f d) (a d)
private def allK (k : Kind) (f : T → T) : T := fun d => .all k (f (tv d) (d+1))
private def absK (k : Kind) (f : T → T) : T := fun d => .abs k (f (tv d) (d+1))

private abbrev E := Nat → Nat → Script
private def arg (introduced : Nat) : E := fun _ depth => .var (depth-introduced-1)
private def fn (a : T) (f : E → E) : E := fun d g => .lam (a d) (f (arg g) d (g+1))
private def ap (f x : E) : E := fun d g => .app (f d g) (x d g)
private def gen (k : Kind) (f : T → E) : E := fun d g => .gen k (f (tv d) (d+1) g)
private def atT (f : E) (a : T) : E := fun d g => .inst (f d g) (a d)

local infixr:45 " ⇒ " => arrow
local infixl:75 " ⋆ " => tap
local infixl:75 " ⬝ " => ap
local infixl:75 " ◁ " => atT

private def verified (s : E) (a : T) :=
  (check [] [] (s 0 0)).bind fun v => matchType v.2 (a 0)

private theorem readback (s : E) (a : T) (h : (verified s a).isSome = true) :
    HasType [] [] (s 0 0).erase (a 0) := ((verified s a).get h).down

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private abbrev star := Kind.star
private abbrev unary := Kind.arr star star
private abbrev binary := Kind.arr star unary
private abbrev index := Kind.arr unary unary
private def poly := allK star fun a => a ⇒ a
private def fixedOut := allK star fun a => poly ⇒ a ⇒ a
private def hTower := absK star fun x => poly ⇒ x
private def doubleH := absK star fun x => poly ⇒ poly ⇒ x
private def rad (e f j : T) := allK star fun x => allK star fun y =>
  e ⋆ (f ⋆ x) ⋆ y ⇒ e ⋆ x ⋆ (j ⋆ y)
private def ops (body : T → T → T → T) :=
  allK binary fun e => allK unary fun f => allK unary fun j => body e f j

private def jointInput (t : T) := ops fun e f j => rad e f j ⇒
  allK star fun x => allK star fun y => e ⋆ (t ⋆ f ⋆ x) ⋆ y ⇒ e ⋆ x ⋆ (t ⋆ j ⋆ y)

private def callbackType := ops fun e f j => rad e f j ⇒
  allK star fun x => allK star fun y => allK star fun v =>
    (e ⋆ x ⋆ (j ⋆ (j ⋆ y)) ⇒ v) ⇒ e ⋆ (f ⋆ (f ⋆ x)) ⋆ y ⇒ v

private def callbackProof := gen binary fun e => gen unary fun f => gen unary fun j =>
  fn (rad e f j) fun step => gen star fun x => gen star fun y => gen star fun v =>
    fn (e ⋆ x ⋆ (j ⋆ (j ⋆ y)) ⇒ v) fun k => fn (e ⋆ (f ⋆ (f ⋆ x)) ⋆ y) fun r =>
      k ⬝ (step ◁ x ◁ (j ⋆ y) ⬝ (step ◁ (f ⋆ x) ◁ y ⬝ r))

private def firstT := absK star fun i => absK star fun _ => i
private def secondT := absK star fun _ => absK star id

private def pushStep := gen star fun _ => gen star fun y => fn y fun r => fn poly fun _ => r
private def peelStep (a : E) := gen star fun x => gen star fun _ => fn (hTower ⋆ x) fun r => r ⬝ a

private def runAt (n : E) := gen star fun v => fn poly fun a => fn v fun x =>
  (fn callbackType fun d =>
    let forward := d ◁ secondT ◁ hTower ◁ hTower ⬝ pushStep
    let backward := d ◁ firstT ◁ hTower ◁ hTower ⬝ peelStep a
    let inc := gen star fun i => gen star fun j => forward ◁ j ◁ i ◁ v
    let dec := gen star fun i => gen star fun j => backward ◁ j ◁ i ◁ v
    let left := absK star fun i => absK star fun _ => i ⇒ v
    let right := absK star fun _ => absK star fun j => j ⇒ v
    let inside := (n ◁ right ◁ doubleH ◁ doubleH ⬝ dec) ◁ v ◁ v ⬝ fn v id
    (n ◁ left ◁ doubleH ◁ doubleH ⬝ inc) ◁ v ◁ v ⬝ inside ⬝ x) ⬝ callbackProof

private def genericJoint := gen index fun t => fn (jointInput t) runAt

/-- One derivation accepts an arbitrary constructor-valued count index, even
    when the index does not represent a numeral. Both calls share the count. -/
theorem jointTarget : HasType [] [] joint ((allK index fun t => jointInput t ⇒ fixedOut) 0) :=
  readback genericJoint (allK index fun t => jointInput t ⇒ fixedOut) rfl


private def countIndex (n : Nat) : Ty :=
  .abs unary (.abs star (Q010.iterTy (.var 1) (.var 0) n))

@[simp] private theorem iterRen (f x : Ty) (n : Nat) (r : Nat → Nat) :
    (Q010.iterTy f x n).rename r = Q010.iterTy (f.rename r) (x.rename r) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [Q010.iterTy, Ty.rename, ih]

@[simp] private theorem iterSub (f x : Ty) (n : Nat) (s : Nat → Ty) :
    (Q010.iterTy f x n).subst s = Q010.iterTy (f.subst s) (x.subst s) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [Q010.iterTy, Ty.subst, ih]

private theorem iterK (kf : HasKind d f unary) (kx : HasKind d x star) (n : Nat) :
    HasKind d (Q010.iterTy f x n) star := by
  induction n with
  | zero => exact kx
  | succ _ ih => exact .app kf ih

private theorem indexK (n : Nat) : HasKind d (countIndex n) index :=
  .abs (.abs (iterK (.var rfl) (.var rfl) n))

private theorem indexRen (r : Nat → Nat) (n : Nat) :
    (countIndex n).rename r = countIndex n := by simp [countIndex,Ty.rename,upRen]

private theorem indexPower (n : Nat) (i j : Nat) :
    Conv (.app (.app (countIndex n) (.var i)) (.var j)) (Q010.iterTy (.var i) (.var j) n) := by
  apply Conv.trans (.app Conv.beta .refl)
  apply Conv.trans Conv.beta
  simp only [instantiate, Ty.subst, iterSub, liftSub, Ty.rename]
  exact .refl

def exactCount (n : Nat) : Ty :=
  .all binary (.all unary (.all unary (.arr (Q012Clients.boundary star star 0 1)
    (Q012Clients.boundary star star 0 n))))

private theorem exactK (n : Nat) : HasKind [] (exactCount n) star := by
  apply HasKind.all
  apply HasKind.all
  apply HasKind.all
  constructor <;> apply HasKind.all <;> apply HasKind.all <;> constructor
  all_goals apply HasKind.app <;> first | apply HasKind.app | skip
  all_goals first | exact .var rfl | exact iterK (.var rfl) (.var rfl) _ | exact .app (.var rfl) (.var rfl)

/-- Every m has a closed usable domain at the very same output schema. -/
theorem everyCountHasItsDomain (n : Nat) :
    HasType [] [] joint (.arr (exactCount n) (fixedOut 0)) ∧
    HasType [] [] (Q010.numeral n) (exactCount n) := by
  refine ⟨?_, Q012Clients.twoIndexNumeral star star n⟩
  have h := HasType.inst jointTarget (indexK n)
  apply HasType.conv h _ (.arr (exactK n) (.all (.arr (.all (.arr (.var rfl) (.var rfl))) (.arr (.var rfl) (.var rfl)))))
  apply Conv.arr _ .refl
  apply Conv.all
  apply Conv.all
  apply Conv.all
  apply Conv.arr .refl
  apply Conv.all
  apply Conv.all
  apply Conv.arr
  · apply Conv.app _ .refl
    apply Conv.app .refl
    change Conv (.app (.app ((((((countIndex n).rename Nat.succ).rename Nat.succ).rename Nat.succ).rename Nat.succ).rename Nat.succ) (.var 3)) (.var 1)) _
    simpa only [indexRen] using indexPower n 3 1
  · apply Conv.app .refl
    change Conv (.app (.app ((((((countIndex n).rename Nat.succ).rename Nat.succ).rename Nat.succ).rename Nat.succ).rename Nat.succ) (.var 2)) (.var 0)) _
    simpa only [indexRen] using indexPower n 2 0

end Target
end Problem5.Work.Q018JointObserver
