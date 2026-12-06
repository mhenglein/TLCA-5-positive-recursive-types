import Problem5.Work.Q098ExternalSupplier
import Problem5.Work.Q097GuardedForm

namespace Problem5.Work.Q098RepeatedFrames

open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal Q071ProducerEdges Q072CanonicalCut
open Q075RedexSites (redexHead)
open Q076Contraction (holeOcc lawsAt operand)
open Q084SupplierSpine (Frame frames)
open Q098FramePaths (lab)
open Q098ExternalSupplier (AtMostOne)

private theorem eachFrame {S : V → Prop} {t : Frame V} {j : Nat} {l : Site m → V} (ls : Laws e p u g m l) (yes : S (l .result))
    (called : ∀ {x}, u x → S x) (propagate : ∀ {h x y}, S h → p h → e h x y → S y)
    (n : Nat) (atJ : (frames n l)[j]? = some t) : p t.head ∧ S t.head ∧ e t.head t.input t.body := by
  induction m generalizing g n j with
  | var => simp [frames] at atJ
  | app f u hf _ => exact hf ls.2.2.1 (called ls.1) (n+1) atJ
  | lam b ih =>
    have child := propagate yes ls.1 ls.2.1
    cases n with
    | succ n => exact ih ls.2.2 child n atJ
    | zero =>
      cases j with
      | zero => cases atJ; exact ⟨ls.1,yes,ls.2.1⟩
      | succ j => exact ih ls.2.2 child 0 atJ

private theorem frameAway {t : Frame V} {j : Nat} {l : Site m → V} (away : ∀ s, l s ≠ h) (n : Nat)
    (atJ : (frames n l)[j]? = some t) : t.head ≠ h := by
  induction m generalizing n j with
  | var => simp [frames] at atJ
  | app f u hf _ => exact hf (fun s => away (.fn s)) (n+1) atJ
  | lam b ih =>
    cases n with
    | succ n => exact ih (fun s => away (.body s)) n atJ
    | zero =>
      cases j with
      | zero => cases atJ; exact away .result
      | succ j => exact ih (fun s => away (.body s)) 0 atJ

def Collision (q : Occ M (redex b W)) : Prop :=
  let fs := frames 0 (lab (.arg q) (.here : Occ W W))
  ∃ (j k : Nat) (x y : Frame (Vertex (Literal M))), j < k ∧
    fs[j]? = some x ∧ fs[k]? = some y ∧ Selected M x.input ∧ Selected M y.input ∧ x.head = y.head

private theorem collision (pos : Positive.HasType [] M t) (two : Q073Reduction.AtMostTwo M)
    (q : Occ M (redex b W)) (need : Selected M (vertex (Literal M) (embedSite (.arg q) .result)))
    (fail : ¬ AtMostOne q) : Collision q := by
  classical
  let l := lab (.arg q) (.here : Occ W W)
  let fs := frames 0 l
  obtain ⟨ss,sc⟩ := scopeAt q
  have ls := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) (.arg q) (RawScope.arg sc)
  have away (s) : l s ≠ redexHead q := by
    intro eq
    have bad := Q081InnerQuiet.embedInj q (Q075RedexSites.redexClass eq)
    cases bad
  have frame {j : Nat} {t : Frame (Vertex (Literal M))} (atJ : fs[j]? = some t) (used : Selected M t.input) :
      ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) t.head t.input t.body ∧ t.head ≠ redexHead q := by
    obtain ⟨p,s,e⟩ := eachFrame (l := l) ls need (fun h => Need.call h)
      (fun yes made step => Need.result yes made step) 0 atJ
    exact ⟨⟨p,s,e,used⟩,frameAway away 0 atJ⟩
  have producer : Producer (Literal M) (redexHead q) := ⟨_,⟨_,.fn q,rfl⟩,rfl⟩
  have step := Edge.site (L := Literal M) (Q062PrincipalGraph.liftArrowAt q .app)
  have red : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) (redexHead q) _ _ :=
    ⟨producer,.call ⟨_,_,q,rfl⟩,step,need⟩
  obtain ⟨a,b,cover⟩ := two
  have hr := cover red
  apply Classical.byContradiction
  intro none
  apply fail
  intro j k x y atJ atK sy sz
  have fx := frame atJ sy
  have fy := frame atK sz
  have hx := cover fx.1
  have hy := cover fy.1
  have same : x.head = y.head := by grind
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · exact (none ⟨j,k,x,y,lt,atJ,atK,sy,sz,same⟩).elim
  · exact eq
  · exact (none ⟨k,j,y,x,gt,atK,atJ,sz,sy,same.symm⟩).elim

/-- A counterexample to #69 must exhibit two different frame positions with
    selected inputs and the same conflicting head, in one explicit open supplier. -/
theorem necessary (pos : Positive.HasType [] m ty) (two : Q073Reduction.AtMostTwo m)
    (excluded : ¬ Omega.Typable m) :
    ∃ C b W, let n := C.fill (redex b W)
      Q097PendingSupply.Moves m n ∧ Positive.HasType [] n ty ∧ Q073Reduction.AtMostTwo n ∧
      Selected n (operand C b W) ∧ ¬ Q001Basis.InScope 0 W ∧ ¬ Omega.Typable n ∧
      Collision (holeOcc (redex b W) C) := by
  obtain ⟨C,b,W,steps,pn,tn,_,sel,openW,no⟩ := Q097GuardedForm.explicitOfExclusion pos two excluded
  refine ⟨C,b,W,steps,pn,tn,sel,openW,no,?_⟩
  apply collision pn tn _ _ (fun one => ?_)
  · simpa only [operand,embedSite,Q076Contraction.atHole] using sel
  · obtain ⟨z,_,hz⟩ := Q098ExternalSupplier.original C pn tn sel one
    exact no ⟨[],[],z,by simp,Q043ConsumerSets.embed hz⟩

end Problem5.Work.Q098RepeatedFrames
