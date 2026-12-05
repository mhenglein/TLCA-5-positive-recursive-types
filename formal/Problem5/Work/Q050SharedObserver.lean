import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q010

namespace Problem5.Work.Q050SharedObserver

/-- Under p,x,h,j the de Bruijn indices are 3,2,1,0. -/
def body (n : Nat) : Term :=
  let observe := Term.app (.var 1)
  let p := Term.var 3
  let x := Term.var 2
  .app (.app (.app (.var 0) (observe x)) (observe (.app p x)))
    (observe (Q010.iterTerm p x n))

def head (n : Nat) : Term := .lam (.lam (.lam (.lam (body n))))
def subject (n : Nat) : Term := .app (head n) Term.kestrel

section Semantic
open Q038SourceSemantics

/-- The assigned value of p is forced even before supplying K, for every environment and result. -/
theorem headForces (h : Equations g (head n) (arrow p result)) : ∃ x tail, p = arrow x x ∧ result = arrow x tail := by
  simp only [head,body,Equations,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at h
  obtain ⟨p',rp,hp,x,rx,hx,observer,rh,_,join,rj,_,last,
    ⟨middle,⟨first,_,u,h1,read1⟩,v,h2,w,applyP,read2⟩,_⟩ := h
  obtain ⟨sameP,sameResult⟩ := arrowInj hp
  have sameInput := (arrowInj (h1.symm.trans h2)).1
  exact ⟨x,rx,by rw [sameP, applyP, ← read2, ← sameInput, ← read1],sameResult.trans hx⟩

theorem equationsAt (laws : RawLaws g m v) : Equations g m (v .result) := by
  induction m generalizing g with
  | var => exact laws
  | lam b ih => exact ⟨_,_,laws.1,ih laws.2⟩
  | app f u hf hu => exact ⟨_, laws.1 ▸ hf laws.2.1, hu laws.2.2⟩

/-- In any raw assignment the literal K occurrence receives exactly X→X,
    where X is the label of H's x binder. K's discarded binder supplies Z in X=Z→X. -/
theorem forcedCycle {v : Site (subject n) → Value} (laws : RawLaws g (subject n) v) :
    let x := v (.fn (.body .binder))
    let z := v (.arg (.body .binder))
    v (.arg .result) = arrow x x ∧ x = arrow z x := by
  obtain ⟨call,fn,k⟩ := laws
  have headLaws : RawLaws g (head n) (fun q => v (.fn q)) := fn
  obtain ⟨xx,tail,pType,outType⟩ := headForces (call ▸ equationsAt headLaws)
  obtain ⟨lambdaP,lambdaX,lambdaRest⟩ := fn
  obtain ⟨lambdaK,lambdaZ,readK⟩ := k
  have project := Option.some.inj readK
  have outerResult := (arrowInj (call.symm.trans lambdaP)).2
  have actualX := (arrowInj (outType.symm.trans (outerResult.trans lambdaX))).1
  obtain ⟨kIn,kOut⟩ := arrowInj (pType.symm.trans lambdaK)
  have loop := (kOut.trans lambdaZ).trans (congrArg (arrow _) (project.symm.trans kIn.symm))
  subst xx
  exact ⟨pType,loop⟩

end Semantic

section Simple
open Q038SourceSemantics
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)

/-- Choose an atom predicate whose output projection is observably different from itself. -/
private def simpleValue : SimpleTy → Value
  | .atom _ => fun p => p 0 = true
  | .arr a b => arrow (simpleValue a) (simpleValue b)

private def output (v : Value) : Value := fun p => v (push p true)

private theorem finiteTail (t : SimpleTy) : output (simpleValue t) ≠ simpleValue t := by
  induction t with
  | atom i =>
    intro eq
    have clash := congrFun eq (fun _ => false)
    simp [output,simpleValue,push] at clash
  | arr a b _ ih =>
    intro eq
    exact ih (congrArg output eq)

private theorem simpleEquations (h : SimplyTyped g m a) :
    Equations (g.map simpleValue) m (simpleValue a) := by
  induction h with
  | var loc => simp [Equations,loc]
  | lam _ ih => exact ⟨_,_,rfl,ih⟩
  | app _ _ hf hu => exact ⟨_,hf,hu⟩

private theorem simpleK (h : SimplyTyped g Term.kestrel t) : ∃ a z, t = .arr a (.arr z a) := by
  cases h with | lam inner => cases inner with
    | lam proj => cases proj with | var loc => cases loc; exact ⟨_,_,rfl⟩

/-- A source operator forcing an endomorphism rejects literal K in ordinary simple types. -/
theorem notSimpleWithK {f : Term}
    (forces : ∀ {g p r}, Equations g f (arrow p r) → ∃ x, p = arrow x x) :
    ¬ SimplyTyped g (.app f Term.kestrel) t := by
  intro h
  cases h with
  | app hf hk =>
    obtain ⟨a,z,rfl⟩ := simpleK hk
    obtain ⟨x,pType⟩ := forces (simpleEquations hf)
    obtain ⟨dom,cod⟩ := arrowInj pType
    have cycle : simpleValue a = arrow (simpleValue z) (simpleValue a) := dom.trans cod.symm
    exact finiteTail a (congrArg output cycle)

theorem notSimplyTyped (n : Nat) : ¬ SimplyTyped g (subject n) t := by
  apply notSimpleWithK
  intro _ _ _ h
  obtain ⟨x, _, eq, _⟩ := headForces h
  exact ⟨x, eq⟩

end Simple

section Source
open Positive

abbrev atom := Ty.var 0
abbrev stream := Ty.mu (.arr (.var 1) (.var 0))
private abbrev step := Ty.arr stream stream
private abbrev see := Ty.arr stream atom
private abbrev combine := Ty.arr atom (.arr atom (.arr atom atom))
abbrev srcResult := Ty.arr stream (.arr see (.arr combine atom))

private theorem iterSource (p : HasType g f step) (x : HasType g u stream) (n : Nat) :
    HasType g (Q010.iterTerm f u n) stream := by
  induction n with
  | zero => exact x
  | succ n ih => exact .app p ih

theorem headSource (n : Nat) : HasType [] (head n) (.arr step srcResult) := by
  let g := [combine,see,stream,step]
  have p : HasType g (.var 3) step := .var rfl rfl
  have x : HasType g (.var 2) stream := .var rfl rfl
  have h : HasType g (.var 1) see := .var rfl rfl
  have j : HasType g (.var 0) combine := .var rfl rfl
  exact .lam rfl (.lam rfl (.lam rfl (.lam rfl
    (.app (.app (.app j (.app h x)) (.app h (.app p x))) (.app h (iterSource p x n))))))

theorem kestrelSource : HasType [] Term.kestrel step :=
  .lam rfl (.fold rfl (.lam rfl (.var rfl rfl)))

theorem positive (n : Nat) : HasType [] (subject n) srcResult :=
  .app (headSource n) kestrelSource

end Source

section Target
open Omega Q043ConsumerSets

abbrev B := Ty.all .star (.var 0)
abbrev supplier := Ty.all .star (.arr (.var 0) (.arr B (.var 0)))
abbrev observerTy := Ty.all .star (.arr (.var 0) B)
abbrev joinTy := Ty.arr B (.arr B (.arr B B))
abbrev resultTy := Ty.arr B (.arr observerTy (.arr joinTy B))

def tower : Nat → Ty
  | 0 => B
  | n+1 => .arr B (tower n)

private theorem properB : Proper d B := .all (.var rfl)
private theorem properSupplier : Proper d supplier := .all (.arr (.var rfl) (.arr properB (.var rfl)))
private theorem properObserver : Proper d observerTy := .all (.arr (.var rfl) properB)
private theorem properJoin : Proper d joinTy := .arr properB (.arr properB (.arr properB properB))
private theorem properTower (n : Nat) : Proper d (tower n) := by
  induction n with
  | zero => exact properB
  | succ n ih => exact .arr properB ih

/-- Each supplying call pushes one B arrow onto the previous iterate's type. -/
theorem iterTarget (p : SystemF d g f supplier) (x : SystemF d g u B) (n : Nat) :
    SystemF d g (Q010.iterTerm f u n) (tower n) := by
  induction n with
  | zero => exact x
  | succ n ih => exact .app (.inst p (properTower n)) ih

theorem headTarget (n : Nat) : SystemF [] [] (head n) (.arr supplier resultTy) := by
  let g := [joinTy,observerTy,B,supplier]
  have p : SystemF [] g (.var 3) supplier := .var rfl properSupplier
  have x : SystemF [] g (.var 2) B := .var rfl properB
  have h : SystemF [] g (.var 1) observerTy := .var rfl properObserver
  have j : SystemF [] g (.var 0) joinTy := .var rfl properJoin
  have observed (k : Nat) : SystemF [] g (.app (.var 1) (Q010.iterTerm (.var 3) (.var 2) k)) B :=
    .app (.inst h (properTower k)) (iterTarget p x k)
  exact .lam properSupplier (.lam properB (.lam properObserver (.lam properJoin
    (.app (.app (.app j (observed 0)) (observed 1)) (observed n)))))

theorem kestrelTarget : SystemF [] [] Term.kestrel supplier :=
  .gen (.lam (.var rfl) (.lam properB (.var rfl (.var rfl))))

theorem systemFTarget (n : Nat) : SystemF [] [] (subject n) resultTy :=
  .app (headTarget n) kestrelTarget

theorem omegaTarget (n : Nat) : Omega.HasType [] [] (subject n) resultTy := embed (systemFTarget n)

end Target
end Problem5.Work.Q050SharedObserver
