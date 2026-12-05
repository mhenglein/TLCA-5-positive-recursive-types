import Problem5.Work.Q023Normalization
import Problem5.Work.Q012Clients

namespace Problem5.Work.Q018JointObserver
open Omega Q013 Q001Basis

/-- The shared precomposition callback λf k r.k (f (f r)). -/
def twiceCallback : Term := .lam (.lam (.lam
  (.app (.var 1) (.app (.var 2) (.app (.var 2) (.var 0))))))

/-- The count indices are in the context inside λd,λx,λa (nearest first). -/
private def countsUsing (outer inner : Term) : Term :=
  let peel := Term.lam (.app (.var 0) (.var 3))
  let step := fun f => Term.app (.var 0) f
  let inside := Term.app (.app inner (step peel)) Term.identity
  .lam (.lam (.app (.lam (.app (.app (.app outer (step Term.kestrel)) inside) (.var 1)))
    twiceCallback))

private abbrev countsBody (outer inner : Nat) := countsUsing (.var outer) (.var inner)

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
    restrictTerm (n := 0) h (by simp [joint,countsBody,countsUsing,twiceCallback,Term.kestrel,Term.identity,InScope]) (by omega)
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
    Positive.HasType g joint (.arr count (.arr q (.arr stream stream))) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  have hd : Positive.HasType (stream :: q :: count :: g) twiceCallback callback :=
    .lam rfl (.lam rfl (.lam rfl (.app (.var rfl rfl)
      (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl))))))
  let ctx := callback :: stream :: q :: count :: g
  have k : Positive.HasType ctx Term.kestrel e :=
    .lam rfl (.fold (b := recBody) rfl (.lam rfl (.var rfl rfl)))
  have l : Positive.HasType ctx (.lam (.app (.var 0) (.var 3))) e :=
    .lam rfl (.app (.unfold (b := recBody) (.var rfl rfl)) (.var rfl rfl))
  have n : Positive.HasType ctx (.var 3) count := .var rfl rfl
  have d : Positive.HasType ctx (.var 0) callback := .var rfl rfl
  have i : Positive.HasType ctx Term.identity e := .lam rfl (.var rfl rfl)
  exact .app (.lam rfl (.app (.app (.app n (.app d k)) (.app (.app n (.app d l)) i)) (.var rfl rfl))) hd

section Reduction
open Q010 Q020Spine

private theorem undoShift (m : Term) (r : Nat → Nat) (s : Nat → Term)
    (ok : ∀ i, s (r i) = .var i) : substTerm s (renameTerm r m) = m := by
  induction m generalizing r s with
  | var i => exact ok i
  | app _ _ hf hx => simp only [renameTerm, substTerm, hf _ _ ok, hx _ _ ok]
  | lam _ ih =>
    apply congrArg Term.lam (ih _ _ ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i => change renameTerm Nat.succ (s (r i)) = _; rw [ok]; rfl

private theorem undoOne (m z : Term) :
    substTerm (fun | 0 => z | i+1 => .var i) (renameTerm Nat.succ m) = m :=
  undoShift _ _ _ (fun _ => rfl)

@[simp] private theorem iterTermSub (s : Nat → Term) (f z : Term) (n : Nat) :
    substTerm s (iterTerm f z n) = iterTerm (substTerm s f) (substTerm s z) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [iterTerm, substTerm, ih]

@[simp] private theorem iterTermRen (r : Nat → Nat) (f z : Term) (n : Nat) :
    renameTerm r (iterTerm f z n) = iterTerm (renameTerm r f) (renameTerm r z) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [iterTerm, renameTerm, ih]

private theorem numeralRuns (n : Nat) (s z : Term) :
    Steps (.app (.app (numeral n) s) z) (iterTerm s z n) := by
  apply Steps.next (.left Beta.root)
  apply Steps.next Beta.root
  simp only [substTerm, iterTermSub]
  exact congrArg (fun t => Steps (iterTerm t z n) (iterTerm s z n)) (undoOne s z) |>.mpr Steps.refl

private def op : Bool → Term
  | true => Term.kestrel
  | false => .lam (.app (.var 0) (.var 2)) -- free a under x

private theorem callbackRuns (b : Bool) (k r : Term) :
    Steps (.app (.app (.app twiceCallback (op b)) k) r)
      (.app k (.app (op b) (.app (op b) r))) := by
  cases b <;> apply Steps.next (.left (.left Beta.root)) <;> apply Steps.next (.left Beta.root) <;>
    apply Steps.next Beta.root
  all_goals
    change Steps (.app (substTerm _ (renameTerm Nat.succ k)) _) _
    exact (congrArg (fun t => Steps (.app t _) _) (undoOne k r)).mpr Steps.refl

private theorem iterMove (f z : Term) (n : Nat) :
    iterTerm f (.app f z) n = iterTerm f z (n+1) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (Term.app f) ih

private theorem composeRuns (b : Bool) (n : Nat) (k r : Term) :
    Steps (.app (iterTerm (.app twiceCallback (op b)) k n) r)
      (.app k (iterTerm (op b) r (2*n))) := by
  induction n generalizing r with
  | zero => exact .refl
  | succ n ih =>
    apply appendSteps (callbackRuns b _ r)
    have s := ih (.app (op b) (.app (op b) r))
    simpa only [iterMove, Nat.mul_add, Nat.mul_one] using s

private theorem coreRuns (p l : Nat) :
  Steps (.app (.app (.app (numeral p) (.app twiceCallback (op true)))
    (.app (.app (numeral l) (.app twiceCallback (op false))) Term.identity)) (.var 0))
      (iterTerm (op false) (iterTerm (op true) (.var 0) (2*p)) (2*l)) := by
  apply appendSteps (leftSteps (numeralRuns p _ _))
  apply appendSteps (composeRuns true p _ _)
  apply appendSteps (leftSteps (numeralRuns l _ _))
  apply appendSteps (composeRuns false l _ _)
  exact .next Beta.root .refl

private theorem stacked (p l : Nat) :
    Steps (.app (.app split (numeral p)) (numeral l))
      (.lam (.lam (iterTerm (op false) (iterTerm (op true) (.var 0) (2*p)) (2*l)))) := by
  apply Steps.next (.left Beta.root)
  apply Steps.next Beta.root
  apply Steps.next (.lam (.lam Beta.root))
  apply lamSteps
  apply lamSteps
  simp [twiceCallback, Term.identity, Term.kestrel, substTerm, renameTerm, upRen, numeral]
  exact coreRuns p l

private theorem jointStacked (n : Nat) :
    Steps (.app joint (numeral n))
      (.lam (.lam (iterTerm (op false) (iterTerm (op true) (.var 0) (2*n)) (2*n)))) := by
  apply Steps.next Beta.root
  apply Steps.next (.lam (.lam Beta.root))
  apply lamSteps
  apply lamSteps
  simp [twiceCallback, Term.identity, Term.kestrel, substTerm, renameTerm, upRen, numeral]
  exact coreRuns n n

private theorem iterArg (f : Term) (h : Steps a b) (n : Nat) :
    Steps (iterTerm f a n) (iterTerm f b n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact appSteps .refl ih

private theorem cancel (r : Term) : Steps (.app (op false) (.app (op true) r)) r := by
  apply Steps.next Beta.root
  apply Steps.next (.left Beta.root)
  apply Steps.next Beta.root
  exact (congrArg (fun t => Steps t r) (undoOne r (.var 1))).mpr Steps.refl

private theorem cancelMany (n : Nat) (r : Term) :
    Steps (iterTerm (op false) (iterTerm (op true) r n) n) r := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [← iterMove (op false)]
    exact appendSteps (iterArg _ (cancel _) n) ih

private theorem iterSum (f r : Term) (n m : Nat) :
    iterTerm f r (n+m) = iterTerm f (iterTerm f r n) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (Term.app f) ih

private def tower (m : Term) : Nat → Term
  | 0 => m
  | n+1 => .lam (renameTerm Nat.succ (tower m n))

private theorem exposeTower (m : Term) (n : Nat) :
    Steps (iterTerm (op true) m n) (tower m n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact appendSteps (appSteps .refl ih) (.next Beta.root .refl)

private theorem leadingRen (m : Term) (r : Nat → Nat) :
    leadingLambdas (renameTerm r m) = leadingLambdas m := by
  induction m generalizing r with
  | var | app => rfl
  | lam b ih => exact congrArg Nat.succ (ih _)

private theorem towerLambdas (n : Nat) :
    leadingLambdas (tower (.var 0) n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tower,leadingLambdas,leadingRen,ih]

/-- The diagonal has a constant normal form. With independent counts the
    same computation exposes twice the excess of the outer count. -/
theorem mixedReduction (l k : Nat) :
    Steps (.app (.app split (numeral (l+k))) (numeral l))
      (.lam (.lam (tower (.var 0) (2*k)))) := by
  apply appendSteps (stacked _ _)
  apply lamSteps
  apply lamSteps
  rw [show 2*(l+k) = 2*k+2*l by omega, iterSum]
  exact appendSteps (cancelMany _ _) (exposeTower _ _)

theorem jointDiagonal (n : Nat) :
    Steps (.app joint (numeral n)) (.lam (.lam (.var 0))) :=
  appendSteps (jointStacked n) (lamSteps (lamSteps (cancelMany _ _)))

private theorem keepResult (s : Steps m n) (h : HasType d [] m t) : HasType d [] n t := by
  induction s with
  | refl => exact h
  | next step _ ih => exact ih (Q015Reduction.subjectReduction h (by simp [Q015Reduction.Good]) step)

theorem mixedSpine (ku : HasKind d u .star) (h : HasType d [] joint (.arr u t))
    (hn : BetaNormal normal) (eq : Conv t normal) (l k : Nat)
    (pTyped : HasType d [] (numeral (l+k)) u) (lTyped : HasType d [] (numeral l) u) :
    2+2*k ≤ arrowSpine normal := by
  have h' := HasType.app (.app (splitAtSameArrow ku h) pTyped) lTyped
  have bound := leadingLambdaBound (keepResult (mixedReduction l k) h') hn eq
  simp only [leadingLambdas,towerLambdas] at bound
  omega

/-- A fixed arrow bounds the spread of all Church counts at its input. -/
theorem countDiameter (ku : HasKind d u .star) (kt : HasKind d t .star)
    (h : HasType d [] joint (.arr u t)) :
    ∃ b, ∀ l k, HasType d [] (numeral (l+k)) u → HasType d [] (numeral l) u →
      2+2*k ≤ b := by
  obtain ⟨n,hn,eq⟩ := Q023Normalization.normalizeKind kt
  exact ⟨_, mixedSpine ku h hn eq⟩

end Reduction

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

/-- The same specified output is used for every input comparison. -/
def rigidOutput := fixedOut 0

theorem atMostOneCount (ku : HasKind d u .star) (h : HasType d [] joint (.arr u rigidOutput))
    (hp : HasType d [] (Q010.numeral p) u) (hl : HasType d [] (Q010.numeral l) u) : p = l := by
  have one (b k : Nat) (h₁ : HasType d [] (Q010.numeral (b+k)) u)
      (h₂ : HasType d [] (Q010.numeral b) u) : k = 0 := by
    have normal : Q020Spine.BetaNormal rigidOutput :=
      .all (.arr (.all (.arr .var .var)) (.arr .var .var))
    have bound := mixedSpine ku h normal .refl b k h₁ h₂
    change 2+2*k ≤ 2 at bound
    omega
  rcases Nat.le_total p l with pl | lp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le pl
    have := one _ k hl hp
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lp
    have := one _ k hp hl
    omega

/-- Exact joint-coverage criterion, including the empty set. -/
theorem rigidCriterion (s : Nat → Prop) :
    (∃ u, HasKind [] u .star ∧ HasType [] [] joint (.arr u rigidOutput) ∧
      ∀ n, s n → HasType [] [] (Q010.numeral n) u) ↔
    (∀ p l, s p → s l → p = l) := by
  constructor
  · rintro ⟨u,ku,h,counts⟩ p l hp hl
    exact atMostOneCount ku h (counts p hp) (counts l hl)
  · intro unique
    by_cases yes : ∃ n, s n
    · obtain ⟨m,hm⟩ := yes
      refine ⟨exactCount m,exactK m,(everyCountHasItsDomain m).1,?_⟩
      intro n hn
      rw [unique n m hn hm]
      exact (everyCountHasItsDomain m).2
    · exact ⟨exactCount 0,exactK 0,(everyCountHasItsDomain 0).1,fun n hn => (yes ⟨n,hn⟩).elim⟩

/-- I and the literal Church one can share the index-one input. -/
theorem jointIdentity : HasType [] [] (.app joint Term.identity) rigidOutput := by
  apply HasType.app (everyCountHasItsDomain 1).1
  apply HasType.gen
  apply HasType.gen
  apply HasType.gen
  have k := exactK 1
  cases k with | all k =>
    cases k with | all k =>
      cases k with | all k =>
        cases k with | arr k _ => exact .lam k (.var rfl k)

/-- A higher-order selector supplies the count. Both actual count arguments
    are present once, ahead of the single literal call to J. -/
private def pick (b : Term) := Term.app (.app b (Q010.numeral 0)) (Q010.numeral 1)
def chooseCount : Term := .lam (.app joint (pick (.var 0)))
private def selectorTy (n : Nat) := Ty.arr (exactCount 0) (.arr (exactCount 1) (exactCount n))

theorem chooseAt (n : Nat) : HasType [] [] chooseCount (.arr (selectorTy n) rigidOutput) := by
  have kb := HasKind.arr (exactK 0) (.arr (exactK 1) (exactK n))
  have lift {m : Term} {t : Ty} (ht : HasType [] [] m t) (scope : InScope 0 m) : HasType [] [selectorTy n] m t :=
    restrictTerm ht scope (by omega)
  have hj := lift (everyCountHasItsDomain n).1 (by
    simp [joint,countsBody,countsUsing,twiceCallback,Term.kestrel,Term.identity,InScope])
  have hz := lift (everyCountHasItsDomain 0).2 (by simp [Q010.numeral, Q010.iterTerm, InScope])
  have ho := lift (everyCountHasItsDomain 1).2 (by simp [Q010.numeral, Q010.iterTerm, InScope])
  exact .lam kb (.app hj (.app (.app (.var rfl kb) hz) ho))

theorem twoSeparateSelectors :
    HasType [] [] Term.kestrel (selectorTy 0) ∧
    HasType [] [] (Q010.numeral 0) (selectorTy 1) :=
  ⟨.lam (exactK 0) (.lam (exactK 1) (.var rfl (exactK 0))),
   .lam (exactK 0) (.lam (exactK 1) (.var rfl (exactK 1)))⟩

private def coloredChoice := countsUsing (pick (.var 4)) (pick (.var 3))

-- A proof-producing replay at the two fixed selectors.
private def betaStep : (m : Term) → Option {n // Beta m n}
  | .var _ => none
  | .lam b => do
    let ⟨_,h⟩ ← betaStep b
    return ⟨_, .lam h⟩
  | .app (.lam b) x => some ⟨_, .root (b := b) (a := x)⟩
  | .app f x =>
    match betaStep f with
    | some ⟨_,h⟩ => some ⟨_,.left h⟩
    | none => do
      let ⟨_,h⟩ ← betaStep x
      return ⟨_, .right h⟩

private def runSteps (fuel : Nat) (m : Term) : {n // Steps m n} :=
  match fuel with
  | 0 => ⟨_,.refl⟩
  | k+1 => match betaStep m with
    | none => ⟨_,.refl⟩
    | some ⟨_,h⟩ => let ⟨_,t⟩ := runSteps k _; ⟨_, .next h t⟩

/-- Even two choices cannot share the selector input at the rigid output.
    On separate calls both selectors return the same observable λa x.x. -/
theorem noJointSelectors (kb : HasKind [] b star)
    (h : HasType [] [] chooseCount (.arr b rigidOutput))
    (hf : HasType [] [] (Q010.numeral 0) b) (ht : HasType [] [] Term.kestrel b) : False := by
  have closedChoice : InScope 0 chooseCount := by
    simp [chooseCount, joint, countsBody, countsUsing, twiceCallback, Term.kestrel,
      Term.identity, Q010.numeral, Q010.iterTerm, pick, InScope]
  have opened := HasType.app (restrictTerm (g' := [b]) h closedChoice (by omega))
    (HasType.var (i := 0) rfl kb)
  have good : Q015Reduction.Good [] [b] := by
    intro i a e
    cases i with
    | zero => simpa using (Option.some.inj e ▸ kb)
    | succ i => simp at e
  have beta₁ := Q015Reduction.subjectReduction opened good (Beta.root (b := .app joint (pick (.var 0))) (a := .var 0))
  have beta₂ := Q015Reduction.subjectReduction beta₁ good (Beta.root (b := countsBody 3 3) (a := pick (.var 0)))
  have fresh : HasType [] [b,b] coloredChoice rigidOutput := by
    apply unshare beta₂ (r := mergeCounts) rfl
    intro i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  have f : HasType [] [] (.lam (.lam coloredChoice)) (.arr b (.arr b rigidOutput)) := .lam kb (.lam kb fresh)
  let mixed := Term.app (.app (.lam (.lam coloredChoice)) (Q010.numeral 0)) Term.kestrel
  have red : Steps mixed (.lam (.lam (.lam (.lam (.var 2))))) := (runSteps 100 mixed).2
  have four := Q020Spine.leadingLambdaBoundAt (keepResult red (.app (.app f hf) ht))
    (.all (.arr (.all (.arr .var .var)) (.arr .var .var)))
  change 4 ≤ 2 at four
  omega

/-- One higher-order binder receives the actual count selector client, then
    calls it on both booleans in the same pure term. -/
def bothChoices : Term := .lam (.app (.lam (.app
  (.app (.var 1) (.app (.var 0) Term.kestrel))
  (.app (.var 0) (Q010.numeral 0)))) chooseCount)

private def zIndex := absK unary fun _ => absK star id
private def oIndex := absK unary fun f => absK star fun x => f ⋆ x
private def zeroCount := gen binary fun e => gen unary fun f => gen unary fun j =>
  fn (rad e f j) fun _ => gen star fun i => gen star fun k => fn (e ⋆ i ⋆ k) id
private def oneCount := gen binary fun e => gen unary fun f => gen unary fun j =>
  fn (rad e f j) fun s => gen star fun i => gen star fun k =>
    fn (e ⋆ (f ⋆ i) ⋆ k) fun x => s ◁ i ◁ k ⬝ x
private def selectorAt (t : T) := jointInput zIndex ⇒ jointInput oIndex ⇒ jointInput t
private def indexedChoose := gen index fun t => fn (selectorAt t) fun b =>
  genericJoint ◁ t ⬝ (b ⬝ zeroCount ⬝ oneCount)
private def joinOut := fixedOut ⇒ fixedOut ⇒ poly
private def bothScript := fn joinOut fun h =>
  (fn (allK index fun t => selectorAt t ⇒ fixedOut) fun f =>
    let takeLeft := fn (jointInput zIndex) fun z => fn (jointInput oIndex) fun _ => z
    let takeRight := fn (jointInput zIndex) fun _ => fn (jointInput oIndex) id
    h ⬝ (f ◁ zIndex ⬝ takeLeft) ⬝ (f ◁ oIndex ⬝ takeRight)) ⬝ indexedChoose

theorem bothChoicesTarget : HasType [] [] bothChoices ((joinOut ⇒ poly) 0) :=
  readback bothScript (joinOut ⇒ poly) rfl

private abbrev srcSelect := Positive.Ty.arr count (.arr count count)
private abbrev srcOut := Positive.Ty.arr q e
private abbrev srcFun := Positive.Ty.arr srcSelect srcOut
private abbrev srcJoin := Positive.Ty.arr srcOut (.arr srcOut q)

theorem chooseSource : Positive.HasType g chooseCount srcFun := by
  have z : Positive.HasType (srcSelect :: g) (Q010.numeral 0) count :=
    .lam rfl (.lam rfl (.var rfl rfl))
  have o : Positive.HasType (srcSelect :: g) (Q010.numeral 1) count :=
    .lam rfl (.lam rfl (.app (.var rfl rfl) (.var rfl rfl)))
  exact .lam rfl (.app jointSource (.app (.app (.var rfl rfl) z) o))

theorem bothChoicesSource : Positive.HasType [] bothChoices (.arr srcJoin q) := by
  let g := [srcFun,srcJoin]
  have f : Positive.HasType g (.var 0) srcFun := .var rfl rfl
  have t : Positive.HasType g Term.kestrel srcSelect := .lam rfl (.lam rfl (.var rfl rfl))
  have u : Positive.HasType g (Q010.numeral 0) srcSelect := .lam rfl (.lam rfl (.var rfl rfl))
  exact .lam rfl (.app (.lam rfl (.app (.app (.var rfl rfl) (.app f t)) (.app f u))) chooseSource)

end Target
end Problem5.Work.Q018JointObserver
