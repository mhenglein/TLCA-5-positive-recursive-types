import Problem5.Work.Q081HeadNormal
import Problem5.Work.Q080NormalTelescope

namespace Problem5.Work.Q084SupplierSpine

open Q001Basis (InScope)
open Q038SourceSemantics (Site Value)
open Q039LinearExpansion (Context redex)
open Q062PrincipalGraph (Occ embedSite)
open Q071Principal (Literal vertex Edge Producer Call Selected Linked)
open Q071ProducerEdges (Need Realized ConflictAt)
open Q072CanonicalCut (Laws)
open Q075Origin (pending)
open Q076Contraction (slot operand)
open Q080NormalTelescope (right rightAdd outputOfArrow distinctAtHead)

structure Frame (V : Type) where
  head : V
  input : V
  body : V

/-- The lambda frames encountered with no arguments waiting on the literal
    function/body path. Applications may alternate arbitrarily with lambdas. -/
def frames {V : Type} : {m : Term} → Nat → (Site m → V) → List (Frame V)
  | .var _, _, _ => []
  | .app f _, k, l => frames (m := f) (k+1) (fun s => l (.fn s))
  | .lam b, 0, l => ⟨l .result,l .binder,l (.body .result)⟩ :: frames (m := b) 0 (fun s => l (.body s))
  | .lam b, k+1, l => frames (m := b) k (fun s => l (.body s))

/-- The final variable vertex and the number of pending arguments at that variable. -/
def finish {V : Type} : {m : Term} → Nat → (Site m → V) → V × Nat
  | .var _, k, l => (l .result,k)
  | .app f _, k, l => finish (m := f) (k+1) (fun s => l (.fn s))
  | .lam b, k, l => finish (m := b) k.pred (fun s => l (.body s))

def quiet {V : Type} (sel : V → Prop) : {m : Term} → Nat → (Site m → V) → Prop
  | .var _, _, _ => True
  | .app f _, k, l => quiet sel (m := f) (k+1) (fun s => l (.fn s))
  | .lam b, k, l => (0 < k → ¬ sel (l .binder)) ∧ quiet sel (m := b) k.pred (fun s => l (.body s))

/-- Syntactic binding of the terminal variable. Frame indices count only
    lambdas that had no argument waiting, in order from the root. -/
inductive Binding where
  | outside (index : Nat)
  | supplied
  | frame (index : Nat)
  deriving DecidableEq, Repr

private def under (k : Nat) : Binding → Binding
  | .outside 0 => if k = 0 then .frame 0 else .supplied
  | .outside (i+1) => .outside i
  | .supplied => .supplied
  | .frame j => .frame (if k = 0 then j+1 else j)

def binding : Term → Nat → Binding
  | .var i, _ => .outside i
  | .app f _, k => binding f (k+1)
  | .lam b, k => under k (binding b k.pred)

private theorem terminal {m : Term} {l : Site m → V} (sc : InScope depth m) (laws : Laws e p u g m l)
    (selected : sel (l .result)) (called : ∀ {h}, u h → sel h)
    (body : ∀ {h a b}, p h → sel h → e h a b → sel b) (q : quiet sel k l) :
    sel (finish k l).1 ∧ match binding m k with
      | .outside i => i < depth ∧ g[i]? = some (finish k l).1
      | .supplied => False
      | .frame j => ∃ t, (frames k l)[j]? = some t ∧ t.input = (finish k l).1 := by
  induction m generalizing g depth k with
  | var i => exact ⟨selected,sc,laws⟩
  | app f a ih _ => exact ih sc.1 laws.2.2.1 (called laws.1) q
  | lam b ih =>
    obtain ⟨yes,found⟩ := ih sc laws.2.2 (body laws.1 selected laws.2.1) q.2
    refine ⟨yes,?_⟩
    simp only [binding]
    cases eq : binding b k.pred with
    | supplied => rw [eq] at found; contradiction
    | outside i =>
      rw [eq] at found
      obtain ⟨lt,loc⟩ := found
      cases i with
      | zero =>
        have matchInput := Option.some.inj loc
        cases k with
        | zero => exact ⟨_,rfl,matchInput⟩
        | succ k => exact (q.1 (Nat.zero_lt_succ _) (matchInput.symm ▸ yes)).elim
      | succ i => exact ⟨by omega,loc⟩
    | frame j =>
      rw [eq] at found
      obtain ⟨t,loc,matchInput⟩ := found
      cases k with
      | zero => exact ⟨t,loc,matchInput⟩
      | succ k => exact ⟨t,loc,matchInput⟩

private theorem afterArrow {v a b : Value} (eq : v = Q038SourceSemantics.arrow a b) (k : Nat) :
    right k b = right (k+1) v := by
  have first : right 1 v = b := eq ▸ outputOfArrow _ _
  rw [← first,rightAdd,Nat.add_comm 1 k]

/-- The semantic output counter increases precisely at unmatched lambdas. -/
theorem positions {m : Term} {l : Site m → V} {sel : V → Prop} (laws : Laws e p u g m l) (real : Realized e vals)
    (selected : sel (l .result)) (called : ∀ {h}, u h → sel h)
    (body : ∀ {h a b}, p h → sel h → e h a b → sel b)
    (atRoot : right k (vals (l .result)) = right offset root) :
    right (finish k l).2 (vals (finish k l).1) = right (offset + (frames k l).length) root ∧
    ∀ i t, (frames k l)[i]? = some t → p t.head ∧ sel t.head ∧ e t.head t.input t.body ∧
      vals t.head = right (offset+i) root := by
  induction m generalizing g offset k with
  | var i => exact ⟨atRoot,by simp [frames]⟩
  | app f a ih _ =>
    exact ih laws.2.2.1 (called laws.1) ((afterArrow (real laws.2.1) k).symm.trans atRoot)
  | lam b ih =>
    have child := body laws.1 selected laws.2.1
    cases k with
    | succ k => exact ih laws.2.2 child ((afterArrow (real laws.2.1) k).trans atRoot)
    | zero =>
      have next : right 0 (vals (l (.body .result))) = right (offset+1) root := by
        simpa only [right,real laws.2.1,outputOfArrow] using congrArg Q041SingleProducer.output atRoot
      obtain ⟨endAt,each⟩ := ih laws.2.2 child next
      constructor
      · simpa [frames,finish,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using endAt
      · intro i t loc
        cases i with
        | zero => cases loc; exact ⟨laws.1,selected,laws.2.1,atRoot⟩
        | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using each i t loc

private theorem toQuiet {W : Term} (q : Occ W m) (lab : Site W → V)
    (ok : ∀ {b} (p : Occ W (.lam b)), 0 < pending p → ¬ sel (lab (embedSite p .binder))) :
    quiet sel (pending q) (fun s => lab (embedSite q s)) := by
  induction m with
  | var => trivial
  | app f a ih _ => exact ih (.fn q)
  | lam b ih => exact ⟨ok q,ih (.body q)⟩

/-! A public boundary for clients whose occurrence is open in the surrounding
    term.  The old `terminal` proof only needs syntactic scope and the local
    quietness condition; exposing this wrapper avoids forcing callers to make
    an open operand closed. -/

theorem terminalAt {V : Type} {e : V → V → V → Prop} {p u : V → Prop} {g : List V}
    {sel : V → Prop} {m : Term} {l : Site m → V} {depth k : Nat}
    (sc : InScope depth m) (laws : Laws e p u g m l) (selected : sel (l .result))
    (called : ∀ {h}, u h → sel h)
    (body : ∀ {h a b}, p h → sel h → e h a b → sel b)
    (quietAt : quiet sel k l) :
    sel (finish k l).1 ∧ match binding m k with
      | .outside i => i < depth ∧ g[i]? = some (finish k l).1
      | .supplied => False
      | .frame j => ∃ t, (frames k l)[j]? = some t ∧ t.input = (finish k l).1 := by
  exact terminal sc laws selected called body quietAt

def labels (c : Context) (b W : Term) : Site W → Q071Principal.Vertex (Literal (c.fill (redex b W))) :=
  fun s => vertex (Literal _) (slot c (.arg s))

/-- On the entire unreduced spine the terminal variable is bound by a unique
    selected unmatched frame. Every other unmatched parameter is unselected. -/
theorem selectedBinder (C : Context) (closed : InScope 0 W)
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    {v w : Q071Principal.Vertex (Literal (C.fill (redex b W)))}
    (link : Linked (C.fill (redex b W)) v w)
    (needed : Selected (C.fill (redex b W)) (operand C b W)) :
    let M := C.fill (redex b W)
    let l := labels C b W
    ∃ j t, binding W 0 = .frame j ∧ (frames 0 l)[j]? = some t ∧
      t.input = (finish 0 l).1 ∧ ∀ i u, (frames 0 l)[i]? = some u →
        (Selected M u.input ↔ i = j) := by
  let M := C.fill (redex b W)
  let L := Literal M
  let l := labels C b W
  let r := Q076Contraction.holeOcc (redex b W) C
  have atOperand : Selected M (vertex L (embedSite (.arg r) .result)) := by
    simpa only [embedSite,r,Q076Contraction.atHole] using needed
  have q : quiet (Selected M) 0 l := by
    apply toQuiet (.here : Occ W W) l
    intro z p live
    have whole := Q081InnerQuiet.innerQuiet pos two link r atOperand p
      (Nat.lt_of_lt_of_le live (Q081InnerQuiet.pendingLe (.arg r) p))
    simpa only [Q076Contraction.atFollow,embedSite,r,Q076Contraction.atHole,labels,l] using whole
  obtain ⟨g,laws⟩ := Q080DelayedOriginal.supplierLaws C pos
  have yes : Selected M (l .result) := needed
  obtain ⟨last,origin⟩ := terminal (l := l) closed laws yes (@Need.call _ _ _ _) (fun p s e => Need.result s p.1 e) q
  cases hb : binding W 0 with
  | supplied => rw [hb] at origin; contradiction
  | outside i => rw [hb] at origin; exact (Nat.not_lt_zero _ origin.1).elim
  | frame j =>
    rw [hb] at origin
    obtain ⟨mark,atJ,endVar⟩ := origin
    obtain ⟨siteValues,_,source⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
    obtain ⟨vals,real⟩ := Q071Principal.realized L (v := siteValues) source
    obtain ⟨endAt,each⟩ := positions (l := l) laws real yes (@Need.call _ _ _ _) (fun p s e => Need.result s p.1 e)
      (k := 0) (offset := 0) (root := vals (l .result)) rfl
    simp only [Nat.zero_add] at endAt each
    obtain ⟨mj,sj,ej,vj⟩ := each j mark atJ
    have sjDom : Selected M mark.input := endVar.symm ▸ last
    refine ⟨j,mark,rfl,atJ,endVar,?_⟩
    intro i u atI
    constructor
    · intro choice
      apply Classical.byContradiction
      intro neq
      obtain ⟨mi,si,ei,vi⟩ := each i u atI
      have distinct := distinctAtHead (List.getElem?_eq_some_iff.mp atJ).choose neq
        (vj ▸ real ej) ((congrArg (fun v => right (finish 0 l).2 (vals v)) endVar).trans endAt)
      have unequal : u.head ≠ mark.head := fun eq =>
        distinct (vi.symm.trans ((congrArg vals eq).trans vj))
      obtain ⟨_,outerLaws⟩ := Q076Contraction.lawsInHole C
        (Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root)
      obtain ⟨x,y,cover⟩ := two
      have outer : vertex L (slot C (.fn .result)) = x ∨ vertex L (slot C (.fn .result)) = y := cover ⟨outerLaws.2.2.1.1,Need.call outerLaws.1,outerLaws.2.1,needed⟩
      have one := cover ⟨mi.1,si,ei,choice⟩
      have other := cover ⟨mj.1,sj,ej,sjDom⟩
      have outside1 := mi.2
      have outside2 := mj.2
      grind only
    · rintro rfl
      obtain rfl := Option.some.inj (atI.symm.trans atJ)
      exact sjDom

end Problem5.Work.Q084SupplierSpine
