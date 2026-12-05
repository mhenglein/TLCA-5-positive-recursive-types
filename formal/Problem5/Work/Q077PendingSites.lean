import Problem5.Work.Q068Shape
import Problem5.Work.Q068Quiet

namespace Problem5.Work.Q077PendingSites

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite RawBounded)
open Q071Principal (Literal Vertex vertex Edge Producer Selected Linked)
open Q071ProducerEdges (ConflictAt)
open Q075Origin (pending)

/-- Literal lambda sites exposed on the function/body spine after static applications. -/
private def available : (m : Term) → (Site m → α) → List α
  | .var _, _ => []
  | .lam b, name => name .result :: available b (fun s => name (.body s))
  | .app f _, name => (available f (fun s => name (.fn s))).tail

private def labels : (m : Term) → (Site m → α) → Nat → Site m → List α
  | m, name, k, .result => (available m name).take k
  | .lam _, _, _, .binder => []
  | .lam b, name, k, .body s => labels b (fun z => name (.body z)) k.pred s
  | .app f _, name, k, .fn s => labels f (fun z => name (.fn z)) (k+1) s
  | .app _ u, name, _, .arg s => labels u (fun z => name (.arg z)) 0 s

private def edges (h a b : List α) := a = [] ∧ b = h.tail

private theorem det : Q071ProducerEdges.FunctionalOn (edges (α := α)) (fun _ => True) :=
  fun _ l r => ⟨l.1.trans r.1.symm,l.2.trans r.2.symm⟩

private theorem takes (xs : List α) (k : Nat) : xs.tail.take k = (xs.take (k+1)).tail := by
  cases xs <;> simp

private theorem laws (bound : RawBounded n m) (name : Site m → α) (k : Nat) :
    Q072CanonicalCut.Laws edges (fun _ => True) (fun _ => True) (List.replicate n []) m (labels m name k) := by
  induction bound generalizing k with
  | var lt => simp [Q072CanonicalCut.Laws,labels,available,lt]
  | lam _ ih =>
    refine ⟨trivial,⟨rfl,?_⟩,ih _ k.pred⟩
    cases k <;> rfl
  | app _ _ ihf ihu =>
    exact ⟨trivial,⟨rfl,takes _ k⟩,ihf _ (k+1),ihu _ 0⟩

private theorem atOccurrence (p : Occ M m) (s : Site m) :
    labels M id 0 (embedSite p s) = labels m (embedSite p) (pending p) s := by
  induction p with
  | here => rfl
  | body p ih => exact ih (.body s)
  | fn p ih => exact ih (.fn s)
  | arg p ih => exact ih (.arg s)

/-- Among the lambda roots of the term, a supplied one is unique in its class. -/
theorem sameLambdaSite (bound : RawBounded 0 M) (p : Occ M (.lam b)) (q : Occ M (.lam u))
    (live : 0 < pending p)
    (eq : vertex (Literal M) (embedSite p .result) = vertex (Literal M) (embedSite q .result)) :
    embedSite p .result = embedSite q .result := by
  obtain ⟨f,images⟩ := Q072CanonicalCut.factorSites (laws bound id 0) det
  have same := congrArg f.map eq
  rw [images,images,atOccurrence,atOccurrence] at same
  cases hp : pending p with
  | zero => omega
  | succ k =>
    cases hq : pending q with
    | zero => simp [labels,available,hp,hq] at same
    | succ j => exact (List.cons.inj (by simpa only [labels,available,hp,hq,List.take_succ_cons] using same)).1

private theorem sourceOfSupplied (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i j) (p : Occ M (.lam b)) (live : 0 < pending p)
    (yes : Selected M (vertex (Literal M) (embedSite p .binder))) :
    vertex (Literal M) (embedSite p .result) = i := by
  have distinct := (Q068Shape.onlyDirection pos two edge).1
  have other : vertex (Literal M) (embedSite p .result) ≠ j := by
    intro eq
    exact Q075Origin.noLinkToPending (Q062PrincipalGraph.rawBoundedOfPositive pos) p live (eq ▸ edge)
  obtain ⟨x,y,cover⟩ := two
  have atP := cover (Q075Origin.pendingConflict p live yes)
  obtain ⟨_,_,_,_,first,last,_⟩ := edge
  have l := cover first
  have r := cover last
  grind

/-- All selected binders that consume static arguments occur at the very same literal lambda. -/
theorem oneSuppliedSite (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i j) (p : Occ M (.lam b)) (q : Occ M (.lam u))
    (pl : 0 < pending p) (ql : 0 < pending q)
    (py : Selected M (vertex (Literal M) (embedSite p .binder)))
    (qy : Selected M (vertex (Literal M) (embedSite q .binder))) :
    embedSite p .result = embedSite q .result :=
  sameLambdaSite (Q062PrincipalGraph.rawBoundedOfPositive pos) p q pl
    ((sourceOfSupplied pos two edge p pl py).trans (sourceOfSupplied pos two edge q ql qy).symm)

/-- A literal lambda consumes a static argument and binds a selected class. -/
def SuppliedConflict (M : Term) (s : Site M) : Prop :=
  ∃ (b : Term) (p : Occ M (.lam b)), embedSite p .result = s ∧ 0 < pending p ∧
    Selected M (vertex (Literal M) (embedSite p .binder))

/-- Failure of strict System F in the positive two-head fragment forces exactly one
    literal lambda to consume a static argument and bind a selected class. -/
theorem uniqueSiteOfNoSystemF (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (excluded : ¬ ∃ t, Q043ConsumerSets.Proper [] t ∧ Q043ConsumerSets.SystemF [] [] M t) :
    ∃ s, SuppliedConflict M s ∧ ∀ z, SuppliedConflict M z → z = s := by
  classical
  have bound := Q062PrincipalGraph.rawBoundedOfPositive pos
  have linked : ∃ i j, Linked M i j := by
    apply Classical.byContradiction
    exact fun none => excluded (Q071Principal.closedNoLinks bound (fun i j h => none ⟨i,j,h⟩))
  obtain ⟨i,j,edge⟩ := linked
  have existsSite : ∃ s, SuppliedConflict M s := by
    apply Classical.byContradiction
    exact fun none => excluded (Q068Quiet.quietSystemF bound
      (fun p live yes => none ⟨_,_,p,rfl,live,yes⟩))
  obtain ⟨s,atS⟩ := existsSite
  refine ⟨s,atS,?_⟩
  obtain ⟨b,p,rfl,pl,py⟩ := atS
  rintro _ ⟨u,q,rfl,ql,qy⟩
  exact oneSuppliedSite pos two edge q p ql pl qy py

end Problem5.Work.Q077PendingSites
