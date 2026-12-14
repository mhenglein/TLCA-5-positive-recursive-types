import Lean.PrivateName
import Problem5.Work.Q112GraphThirteen
import Problem5.Work.Q110OuterCall

namespace Problem5.Work.Q120Negative
open Q038SourceSemantics (Value Equations arrow arrowInj oddInputs)
open Q112GraphThirteen (SignedWalk noOddSignedCycle)
open Q039LinearExpansion (nodes)

/- Number the result of a non-variable at n and reserve 2 * nodes m sites.
   A variable reads the number of its own binder, with no new equation. -/
private structure Edge where
  src : Nat
  dom : Nat
  cod : Nat

private def graph (g : List Nat) (n : Nat) : Term → Nat × List Edge
  | .var i => (g[i]?.getD 0, [])
  | .lam b =>
    let (j,es) := graph ((n+1)::g) (n+2) b
    (n, ⟨n,n+1,j⟩ :: es)
  | .app f u =>
    let (j,es) := graph g (n+1) f
    let (k,fs) := graph g (n+1+2*nodes f) u
    (n, ⟨j,k,n⟩ :: es ++ fs)

private def Valid (v : Nat → Value) (es : List Edge) :=
  ∀ e ∈ es, v e.src = arrow (v e.dom) (v e.cod)

private def Same (n : Nat) (v w : Nat → Value) := ∀ i, i < n → v i = w i

private theorem mapSame {g : List Nat} (small : ∀ i ∈ g, i < n) (eq : Same n v w) :
    g.map v = g.map w :=
  List.map_congr_left (fun i h => eq i (small i h))

/-- Allocate values from a semantic derivation. The result is stable under
all later allocations beyond this subtree's interval. -/
private theorem allocate (m : Term) {g : List Nat} {v : Nat → Value}
    (small : ∀ i ∈ g, i < n) (h : Equations (g.map v) m a) :
    ∃ w, Same n v w ∧ ∀ z, Same (n+2*nodes m) w z →
      z (graph g n m).1 = a ∧ Valid z (graph g n m).2 := by
  induction m generalizing g n v a with
  | var i =>
    refine ⟨v,fun _ _ => rfl,?_⟩
    intro z eq
    obtain ⟨j,hit,rfl⟩ := Option.map_eq_some_iff.mp (show g[i]?.map v = some a by
      simpa only [Equations,List.getElem?_map] using h)
    have lt := small j (List.mem_of_getElem? hit)
    exact ⟨by simpa [graph,hit] using (eq j (by omega)).symm, by simp [graph,Valid]⟩
  | lam b ih =>
    obtain ⟨x,y,rfl,hb⟩ := h
    let v' := fun i => if i = n then arrow x y else if i = n+1 then x else v i
    have old : Same n v v' := by intro i hi; simp [v',show i ≠ n by omega,show i ≠ n+1 by omega]
    have sm : ∀ i ∈ (n+1)::g, i < n+2 := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | inside
      · omega
      · have := small i inside; omega
    obtain ⟨w,ok,rest⟩ := ih (v := v') (a := y) sm (by
      rw [List.map_cons,← mapSame small old]
      simpa [v'] using hb)
    refine ⟨w,fun i lt => (old i lt).trans (ok i (by omega)),?_⟩
    intro z eq
    rw [nodes] at eq
    have atN : z n = arrow x y := by
      rw [← eq n (by omega),← ok n (by omega)]
      simp [v']
    have atB : z (n+1) = x := by
      rw [← eq (n+1) (by omega),← ok (n+1) (by omega)]
      simp [v']
    obtain ⟨root,edges⟩ := rest z (fun i lt => eq i (by omega))
    refine ⟨atN,?_⟩
    intro e he
    change e ∈ (⟨n,n+1,(graph ((n+1)::g) (n+2) b).1⟩ : Edge) :: _ at he
    rcases List.mem_cons.mp he with rfl | tail
    · exact atN.trans (congr (congrArg arrow atB) root).symm
    · exact edges e tail
  | app f u left right =>
    obtain ⟨b,hf,hu⟩ := h
    let v' := fun i => if i = n then a else v i
    have old : Same n v v' := by intro i hi; simp [v',show i ≠ n by omega]
    have sm : ∀ i ∈ g, i < n+1 := fun i hi => Nat.lt_succ_of_lt (small i hi)
    obtain ⟨w,hw,rf⟩ := left (v := v') (a := arrow b a) sm (by rw [← mapSame small old]; exact hf)
    have keep : Same n v w := fun i lt => (old i lt).trans (hw i (by omega))
    have sm' : ∀ i ∈ g, i < n+1+2*nodes f := by intro i hi; have := sm i hi; omega
    obtain ⟨s,hs,ru⟩ := right (v := w) (a := b) sm' (by rw [← mapSame small keep]; exact hu)
    refine ⟨s,fun i lt => (keep i lt).trans (hs i (by omega)),?_⟩
    intro z eq
    rw [nodes] at eq
    have atN : z n = a := by
      rw [← eq n (by omega),← hs n (by omega),← hw n (by omega)]
      simp [v']
    obtain ⟨fn,ef⟩ := rf z (fun i lt => (hs i lt).trans (eq i (by omega)))
    obtain ⟨arg,eu⟩ := ru z (fun i lt => eq i (by omega))
    refine ⟨atN,?_⟩
    intro e he
    change e ∈ (⟨(graph g (n+1) f).1,(graph g (n+1+2*nodes f) u).1,n⟩ : Edge) :: _ at he
    rcases List.mem_cons.mp he with rfl | tail
    · exact fn.trans (congr (congrArg arrow arg) atN).symm
    · exact (List.mem_append.mp tail).elim (ef e) (eu e)

/- Equal heads force equal domains and equal codomains. At each step
rewrite the endpoints of all equations, keeping their semantic values. -/
private def merge (es : List Edge) : Option (Nat × Nat) :=
  es.findSome? fun e => es.findSome? fun f =>
    if e.src != f.src then none
    else if e.dom != f.dom then some (e.dom,f.dom)
    else if e.cod != f.cod then some (e.cod,f.cod) else none

private theorem found {xs : List α} {f : α → Option β} (h : xs.findSome? f = some b) :
    ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases r : f x with
    | some a => simp [List.findSome?,r] at h; subst a; exact ⟨x,by simp,r⟩
    | none =>
      obtain ⟨y,mem,res⟩ := ih (by simpa [List.findSome?,r] using h)
      exact ⟨y,List.mem_cons_of_mem _ mem,res⟩

private theorem equal (valid : Valid v es) (hit : merge es = some (i,j)) : v i = v j := by
  obtain ⟨e,he,inner⟩ := found hit
  obtain ⟨f,hf,h⟩ := found inner
  by_cases same : e.src = f.src
  · have inj := arrowInj (((valid e he).symm.trans (congrArg v same)).trans (valid f hf))
    simp only [same, bne_self_eq_false, Bool.false_eq_true, if_false] at h
    split at h
    · cases h; exact inj.1
    · split at h
      · cases h; exact inj.2
      · contradiction
  · simp [same] at h

private def identify (i j : Nat) (es : List Edge) :=
  let r := fun x => if x == i then j else x
  es.map (fun e => (⟨r e.src,r e.dom,r e.cod⟩ : Edge))

private def compress : Nat → List Edge → List Edge
  | 0, es => es
  | n+1, es =>
    match merge es with
    | none => es
    | some (i,j) => compress n (identify i j es)

private theorem preserved (valid : Valid v es) (n : Nat) : Valid v (compress n es) := by
  induction n generalizing es with
  | zero => exact valid
  | succ n ih =>
    cases step : merge es with
    | none => simpa [compress,step] using valid
    | some p =>
      obtain ⟨i,j⟩ := p
      have eq := equal valid step
      have repl (x) : v (if x == i then j else x) = v x := by
        by_cases h : x = i <;> simp [h,eq]
      rw [compress,step]
      apply ih
      intro e he
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp he
      simpa only [repl] using valid a mem

/-- Follow a proposed path. At a missing edge the checker fails closed. -/
private def follow (es : List Edge) : Nat → List Bool → Option Nat
  | i, [] => some i
  | i, b::bs => do
    let e ← es.find? (fun e => e.src == i)
    follow es (if b then e.cod else e.dom) bs

private theorem walk (valid : Valid v es) (path : follow es i bs = some j) :
    SignedWalk (fun x : Value => x) (v i) bs (v j) := by
  induction bs generalizing i with
  | nil => cases path; exact .nil
  | cons b bs ih =>
    cases hit : es.find? (fun e => e.src == i) with
    | none => simp [follow,hit] at path
    | some e =>
      have h := valid e (List.mem_of_find?_eq_some hit)
      have test := List.find?_some hit
      have id : e.src = i := beq_iff_eq.mp test
      rw [id] at h
      cases b
      · exact .input h (ih (by simpa [follow,hit] using path))
      · exact .output h (ih (by simpa [follow,hit] using path))

def negative (m : Term) (bs : List Bool) : Bool :=
  let es := compress (2*nodes m) (graph [] 0 m).2
  oddInputs bs && es.any (fun e => follow es e.src bs == some e.src)

local macro "source%" : term => do
  let base := `Problem5.Work.Q110OuterCall
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ `restrictSource))

theorem negativeSound (sc : Q001Basis.InScope 0 m) (ok : negative m bs = true) :
    ¬ Positive.Typable m := by
  rintro ⟨_,a,_,typed⟩
  have closed : Positive.HasType [] m a := (source%) typed sc (by omega)
  have laws := Q038SourceSemantics.sourceEquations closed (fun _ _ => False)
  obtain ⟨v,_,all⟩ := allocate m (n := 0) (g := []) (v := fun _ _ => False) (by simp) laws
  have valid := preserved (all v (fun _ _ => rfl)).2 (2*nodes m)
  obtain ⟨odd,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,_,cycle⟩ := List.any_eq_true.mp hit
  exact noOddSignedCycle (walk valid (beq_iff_eq.mp cycle)) odd

end Problem5.Work.Q120Negative
