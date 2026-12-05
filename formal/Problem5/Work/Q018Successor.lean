import Problem5.Work.Q010

namespace Problem5.Work.Q018Successor
open Omega

/- A finite Church-style certificate. Each successful return carries the actual
   Omega derivation. The reduction fuel affects only success of checking. -/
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

private abbrev star := Kind.star
private abbrev unary := Kind.arr star star
private abbrev binary := Kind.arr star unary
private abbrev index := Kind.arr unary unary
private def q := allK star fun a => a ⇒ a
private def bot := allK star id
private def tail := absK star fun x => q ⇒ x
private def zero := absK unary fun _ => absK star id
private def succ (t : T) := absK unary fun f => absK star fun x => f ⋆ (t ⋆ f ⋆ x)
private def stage (t x : T) := t ⋆ tail ⋆ x
private def plus (e : T) := allK star fun i => allK star fun j =>
  e ⋆ (tail ⋆ i) ⋆ j ⇒ e ⋆ i ⋆ (tail ⋆ j)
private def minus (e : T) := allK star fun i => allK star fun j =>
  e ⋆ i ⋆ (tail ⋆ j) ⇒ e ⋆ (tail ⋆ i) ⋆ j
private def word (t : T) := allK binary fun e => plus e ⇒ minus e ⇒
  allK star fun i => allK star fun j =>
    e ⋆ i ⋆ stage t j ⇒ e ⋆ i ⋆ stage t j
private def growType := allK index fun t => word t ⇒ word (succ t)
private def obsType := allK index fun t => word t ⇒ q
private def kont := allK index fun t => word t ⇒ q ⇒ q
private def state := kont ⇒ q
private def natAt (a : T) := (a ⇒ a) ⇒ a ⇒ a
private def handler := allK star fun x => x ⇒ x ⇒ q
private def joinType := q ⇒ q ⇒ q

private def emptyAt (t : T) := gen binary fun e => fn (plus e) fun _ => fn (minus e) fun _ =>
  gen star fun i => gen star fun j => fn (e ⋆ i ⋆ stage t j) id
private def emptyWord := emptyAt zero

private def pump := gen index fun t => fn (word t) fun w => gen binary fun e =>
  fn (plus e) fun p => fn (minus e) fun l => gen star fun i => gen star fun j =>
    fn (e ⋆ i ⋆ stage (succ t) j) fun z =>
      p ◁ i ◁ stage t j ⬝
        ((w ◁ e ⬝ p ⬝ l) ◁ (tail ⋆ i) ◁ j ⬝ (l ◁ i ◁ stage t j ⬝ z))

private def fst := absK star fun i => absK star fun _ => i
private def snd := absK star fun _ => absK star id
private def push (axis : T) := gen star fun i => gen star fun j =>
  fn (axis ⋆ i ⋆ j) fun r => fn q fun _ => r
private def peel (axis : T) (a : E) := gen star fun i => gen star fun j =>
  fn (q ⇒ axis ⋆ i ⋆ j) fun r => r ⬝ a

private def observe (a x h : E) := gen index fun t => fn (word t) fun w =>
  let v := stage t q
  let left := (w ◁ snd ⬝ push snd ⬝ peel snd a) ◁ v ◁ q ⬝ (x ◁ v)
  let right := (w ◁ fst ⬝ peel fst a ⬝ push fst) ◁ v ◁ q ⬝ (x ◁ v)
  h ◁ v ⬝ left ⬝ right

private def advance (g c j : E) := fn state fun b => fn kont fun k =>
  b ⬝ (gen index fun t => fn (word t) fun w => fn q fun r =>
    (fn (word (succ t)) fun u => k ◁ succ t ⬝ u ⬝ (j ⬝ r ⬝ (c ◁ succ t ⬝ u))) ⬝ (g ◁ t ⬝ w))

private def seed (c : E) := fn kont fun k => k ◁ zero ⬝ emptyWord ⬝ (c ◁ zero ⬝ emptyWord)
private def last := gen index fun t => fn (word t) fun _ => fn q id

private def machine := fn growType fun g => fn obsType fun c => fn (natAt state) fun n =>
  fn joinType fun j => (fn (state ⇒ state) fun u => n ⬝ u ⬝ (u ⬝ (u ⬝ seed c)) ⬝ last) ⬝ advance g c j

private def program := fn q fun a => fn bot fun x => fn handler fun h =>
  machine ⬝ pump ⬝ observe a x h

private def verified (s : E) (a : T) :=
  (check [] [] (s 0 0)).bind fun v => matchType v.2 (a 0)

private theorem readback (s : E) (a : T) (h : (verified s a).isSome = true) :
    HasType [] [] (s 0 0).erase (a 0) := ((verified s a).get h).down

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem emptyTyped : HasType [] [] (emptyWord 0 0).erase (word zero 0) :=
  readback emptyWord (word zero) rfl

theorem pumpTyped : HasType [] [] (pump 0 0).erase (growType 0) :=
  readback pump growType rfl

def pairedProgram : Term := (program 0 0).erase
def pairedType : Ty := (q ⇒ bot ⇒ handler ⇒ natAt state ⇒ joinType ⇒ q) 0

theorem pairedTyping : HasType [] [] pairedProgram pairedType :=
  readback program (q ⇒ bot ⇒ handler ⇒ natAt state ⇒ joinType ⇒ q) rfl

def packedState : Ty := state 0

theorem stableSeed : HasType [] [] ((fn obsType seed) 0 0).erase ((obsType ⇒ state) 0) :=
  readback (fn obsType seed) (obsType ⇒ state) rfl

theorem stableUpdate : HasType [] []
    ((fn growType fun g => fn obsType fun c => fn joinType (advance g c)) 0 0).erase
    ((growType ⇒ obsType ⇒ joinType ⇒ state ⇒ state) 0) :=
  readback (fn growType fun g => fn obsType fun c => fn joinType (advance g c))
    (growType ⇒ obsType ⇒ joinType ⇒ state ⇒ state) rfl

theorem uniformObserver : HasType [] []
    ((fn q fun a => fn bot fun x => fn handler (observe a x)) 0 0).erase
    ((q ⇒ bot ⇒ handler ⇒ obsType) 0) :=
  readback (fn q fun a => fn bot fun x => fn handler (observe a x)) (q ⇒ bot ⇒ handler ⇒ obsType) rfl

/- Companion: export the first field before calling c. Zero can be supplied at
   an input whose two forced updates end at a known word stage. -/
private def power (n : Nat) (f x : T) : T :=
  match n with
  | 0 => x
  | m+1 => f ⋆ power m f x
private def numeralIndex (k : Nat) := absK unary fun f => absK star fun x => power k f x
private def answer (k : T) := word k
private def box (k : T) (t : T) := (word t ⇒ q ⇒ answer k) ⇒ answer k
private def nextBox (k : T) := allK index fun t => box k t ⇒ box k (succ t)
private def warmSeed (k : T) := allK index fun t => box k (succ (succ t))
private def exitCount (k : T) := nextBox k ⇒ warmSeed k ⇒ box k k

private def advanceBox (bound : T) (g c j : E) := gen index fun t =>
  fn (box bound t) fun b => fn (word (succ t) ⇒ q ⇒ answer bound) fun k =>
    b ⬝ (fn (word t) fun w => fn q fun r =>
      (fn (word (succ t)) fun u => k ⬝ u ⬝ (j ⬝ r ⬝ (c ◁ succ t ⬝ u))) ⬝ (g ◁ t ⬝ w))

private def seedBox (bound : T) (t : T) (c : E) := fn (word t ⇒ q ⇒ answer bound) fun k =>
  k ⬝ emptyAt t ⬝ (c ◁ t ⬝ emptyAt t)

private def exitMachine (bound : T) := fn growType fun g => fn obsType fun c => fn (exitCount bound) fun n =>
  fn joinType fun j => (fn (nextBox bound) fun u =>
    let start := gen index fun t => u ◁ succ t ⬝ (u ◁ t ⬝ seedBox bound t c)
    let b := n ⬝ u ⬝ start
    c ◁ bound ⬝ (b ⬝ (fn (answer bound) fun w => fn q fun _ => w))) ⬝ advanceBox bound g c j

private def exitScript (bound : T) := fn (exitCount bound) fun n =>
  fn q fun a => fn bot fun x => fn handler fun h => fn joinType fun j =>
    exitMachine bound ⬝ pump ⬝ observe a x h ⬝ n ⬝ j

private def observed := q ⇒ bot ⇒ handler ⇒ joinType ⇒ q
private def atExit (k : T) := exitCount k ⇒ observed
private def genericExport := gen index exitScript
def exportProgram : Term := (genericExport 0 0).erase

/-- The final stage can be any constructor of the index kind. -/
theorem exportAtEveryStage :
    HasType [] [] exportProgram ((allK index atExit) 0) :=
  readback genericExport (allK index atExit) rfl

private def allowance (k : Nat) := numeralIndex (k+2)

theorem exportTyping : HasType [] [] exportProgram ((atExit (allowance 0)) 0) :=
  .inst exportAtEveryStage (a := allowance 0 0) (by
    exact ((kindOf [] (allowance 0 0)).get (by rfl)).2)

theorem exportAtZero : HasType [] [] (.app exportProgram (.lam (.lam (.var 0)))) (observed 0) :=
  .app exportTyping (readback (fn (nextBox (allowance 0)) fun _ =>
    fn (warmSeed (allowance 0)) fun z => z ◁ zero) (exitCount (allowance 0)) rfl)

theorem exportAllowanceTwo : HasType [] [] exportProgram ((atExit (allowance 2)) 0) :=
  .inst exportAtEveryStage (a := allowance 2 0) (by
    exact ((kindOf [] (allowance 2 0)).get (by rfl)).2)

private def countAtTwo (m : Fin 3) := fn (nextBox (allowance 2)) fun f => fn (warmSeed (allowance 2)) fun z =>
  match m with
  | 0 => z ◁ numeralIndex 2
  | 1 => f ◁ numeralIndex 3 ⬝ (z ◁ numeralIndex 1)
  | 2 => f ◁ numeralIndex 3 ⬝ (f ◁ numeralIndex 2 ⬝ (z ◁ zero))

theorem threeCountsAtOneInput :
    HasType [] [] (Q010.numeral 0) (exitCount (allowance 2) 0) ∧
    HasType [] [] (Q010.numeral 1) (exitCount (allowance 2) 0) ∧
    HasType [] [] (Q010.numeral 2) (exitCount (allowance 2) 0) :=
  ⟨readback (countAtTwo 0) (exitCount (allowance 2)) rfl, readback (countAtTwo 1) (exitCount (allowance 2)) rfl,
    readback (countAtTwo 2) (exitCount (allowance 2)) rfl⟩

/-- All iteration counts share the actual program's numeral input type. -/
theorem allCounts (n : Nat) : HasType [] [] (Q010.numeral n) (natAt state 0) := by
  have kb : HasKind [] (state 0) .star := ((proper [] (state 0)).get (by rfl)).down
  have ku := kb.arr kb
  apply HasType.lam ku
  apply HasType.lam kb
  induction n with
  | zero => exact .var rfl kb
  | succ n ih => exact .app (.var rfl ku) ih

section Source
private abbrev oq := Positive.Ty.var 0
private abbrev result := Positive.Ty.var 1
private abbrev body := Positive.Ty.arr (.var 1) (.var 0)
private abbrev stream := Positive.Ty.mu body
private abbrev endo := Positive.Ty.arr stream stream
private abbrev sw := Positive.Ty.arr endo (.arr endo endo)
private abbrev sk := Positive.Ty.arr sw (.arr result result)
private abbrev sb := Positive.Ty.arr sk result
private abbrev sg := Positive.Ty.arr sw sw
private abbrev sc := Positive.Ty.arr sw result
private abbrev su := Positive.Ty.arr sb sb
private abbrev sn := Positive.Ty.arr su su
private abbrev sj := Positive.Ty.arr result (.arr result result)

private def eTerm : Term := .lam (.lam (.lam (.var 0)))
private def gTerm : Term := .lam (.lam (.lam (.lam (.app (.var 2)
  (.app (.app (.app (.var 3) (.var 2)) (.var 1)) (.app (.var 1) (.var 0)))))))
private def observerTerm (extra : Nat) : Term :=
  let l := Term.lam (.app (.var 0) (.var (4+extra)))
  let run := fun p q => Term.app (.app (.app (.var 0) p) q) (.var (2+extra))
  .lam (.app (.app (.var (1+extra)) (run Term.kestrel l)) (run l Term.kestrel))
private abbrev oTerm := observerTerm 0
private def uTerm : Term :=
  let save := Term.lam (.app (.app (.var 3) (.var 0))
    (.app (.app (.var 5) (.var 1)) (.app (.var 7) (.var 0))))
  .lam (.lam (.app (.var 1) (.lam (.lam (.app save (.app (.var 7) (.var 1)))))))
private def bTerm : Term := .lam (.app (.app (.var 0) eTerm) (.app (.var 4) eTerm))
private def machineTerm : Term :=
  let twice := Term.app (.var 0) (.app (.var 0) bTerm)
  let use := Term.lam (.app (.app (.app (.var 2) (.var 0)) twice) (.lam (.lam (.var 0))))
  .lam (.lam (.lam (.lam (.app use uTerm))))

/-- Erasure identifies the checked target with an independently spelled pure tree. -/
theorem literalProgram : pairedProgram =
    .lam (.lam (.lam (.app (.app machineTerm gTerm) oTerm))) := rfl

private def exitMachineTerm : Term :=
  let twice := Term.app (.var 0) (.app (.var 0) bTerm)
  let getFirst := Term.lam (.lam (.var 1))
  let use := Term.lam (.app (.var 3) (.app (.app (.app (.var 2) (.var 0)) twice) getFirst))
  .lam (.lam (.lam (.lam (.app use uTerm))))

theorem literalExport : exportProgram =
    .lam (.lam (.lam (.lam (.lam
      (.app (.app (.app (.app exitMachineTerm gTerm) (observerTerm 1)) (.var 4)) (.var 0)))))) := rfl

private theorem se : Positive.HasType g eTerm sw := .lam rfl (.lam rfl (.lam rfl (.var rfl rfl)))
private theorem growSource : Positive.HasType g gTerm sg := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  have w : Positive.HasType (stream :: endo :: endo :: sw :: g) (.var 3) sw := .var rfl rfl
  exact .app (.var rfl rfl) (.app (.app (.app w (.var rfl rfl)) (.var rfl rfl))
    (.app (.var rfl rfl) (.var rfl rfl)))

private abbrev sh := Positive.Ty.arr stream (.arr stream result)

private theorem observeSource : Positive.HasType [sh,stream,oq] oTerm sc := by
  let ctx := [sw,sh,stream,oq]
  have p : Positive.HasType ctx Term.kestrel endo :=
    .lam rfl (.fold (b := body) rfl (.lam rfl (.var rfl rfl)))
  have l : Positive.HasType ctx (.lam (.app (.var 0) (.var 4))) endo :=
    .lam rfl (.app (.unfold (b := body) (.var rfl rfl)) (.var rfl rfl))
  have w : Positive.HasType ctx (.var 0) sw := .var rfl rfl
  have x : Positive.HasType ctx (.var 2) stream := .var rfl rfl
  exact .lam rfl (.app (.app (.var rfl rfl) (.app (.app (.app w p) l) x))
    (.app (.app (.app w l) p) x))

private theorem advanceSource : Positive.HasType (sj :: sn :: sc :: sg :: g) uTerm su := by
  let ctx := result :: sw :: sk :: sb :: sj :: sn :: sc :: sg :: g
  let save := Term.lam (.app (.app (.var 3) (.var 0))
    (.app (.app (.var 5) (.var 1)) (.app (.var 7) (.var 0))))
  have saveOk : Positive.HasType ctx save (.arr sw result) :=
    .lam rfl (.app (.app (.var rfl rfl) (.var rfl rfl))
      (.app (.app (.var rfl rfl) (.var rfl rfl)) (.app (.var rfl rfl) (.var rfl rfl))))
  exact .lam rfl (.lam rfl (.app (.var rfl rfl)
    (.lam rfl (.lam rfl (.app saveOk (.app (.var rfl rfl) (.var rfl rfl)))))))

private theorem machineSource :
    Positive.HasType g machineTerm (.arr sg (.arr sc (.arr sn (.arr sj result)))) := by
  let ctx := su :: sj :: sn :: sc :: sg :: g
  have b : Positive.HasType ctx bTerm sb :=
    .lam rfl (.app (.app (.var rfl rfl) se) (.app (.var rfl rfl) se))
  have u : Positive.HasType ctx (.var 0) su := .var rfl rfl
  have n : Positive.HasType ctx (.var 2) sn := .var rfl rfl
  have getLast : Positive.HasType ctx (.lam (.lam (.var 0))) sk :=
    .lam rfl (.lam rfl (.var rfl rfl))
  have use := Positive.HasType.app (.app (.app n u) (.app u (.app u b))) getLast
  exact .lam rfl (.lam rfl (.lam rfl (.lam rfl (.app (.lam rfl use) advanceSource))))

theorem pairedSource : Positive.HasType [] pairedProgram
    (.arr oq (.arr stream (.arr sh (.arr sn (.arr sj result))))) := by
  rw [literalProgram]
  exact .lam rfl (.lam rfl (.lam rfl (.app (.app machineSource growSource) observeSource)))

end Source
end Problem5.Work.Q018Successor
