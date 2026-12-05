import Problem5.Work.Q073Reduction

namespace Problem5.Work.Q075Origin

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite RawBounded)
open Q071Principal (Literal Vertex vertex Edge Selected Producer Linked)
open Q071ProducerEdges (Through ConflictAt)
open Q072CanonicalCut (Laws)

/-- Outstanding applications on the route to an occurrence. Only the function
    receives the pending argument. An intervening lambda consumes one. -/
def pending : {m : Term} → Occ M m → Nat
  | _, .here => 0
  | _, .body p => (pending p).pred
  | _, .fn p => pending p + 1
  | _, .arg _ => 0

/-- Available lambdas along the function/body spine. A variable supplies none. -/
def capacity : Term → Nat
  | .var _ => 0
  | .lam b => capacity b + 1
  | .app f _ => (capacity f).pred

/-- At each result site, count the pending arguments for which there is a lambda.
    Binder sites and the roots of arguments get zero. -/
private def depth : (m : Term) → Nat → Site m → Nat
  | m, k, .result => min k (capacity m)
  | .lam _, _, .binder => 0
  | .lam b, k, .body s => depth b k.pred s
  | .app f _, k, .fn s => depth f (k+1) s
  | .app _ u, _, .arg s => depth u 0 s

private def edge (h a b : Nat) := a = 0 ∧ b = h.pred

private theorem deterministic : Q071ProducerEdges.FunctionalOn edge (fun _ => True) :=
  fun _ first second => ⟨first.1.trans second.1.symm, first.2.trans second.2.symm⟩

private theorem depthLaws (bounded : RawBounded n m) (k : Nat) :
    Laws edge (fun _ => True) (fun _ => True) (List.replicate n 0) m (depth m k) := by
  induction bounded generalizing k with
  | var bound => simp [Laws, depth, capacity, bound]
  | lam _ ih =>
    refine ⟨trivial, ⟨rfl, ?_⟩, ih k.pred⟩
    simp only [depth, capacity, Nat.pred_eq_sub_one]; omega
  | app _ _ ihf ihu =>
    refine ⟨trivial, ⟨by simp [depth], ?_⟩, ihf (k+1), ihu 0⟩
    simp only [depth, capacity, Nat.pred_eq_sub_one]; omega

private theorem atSite (p : Occ M m) (s : Site m) :
    depth M 0 (embedSite p s) = depth m (pending p) s := by
  induction p with
  | here => rfl
  | body _ ih => exact ih (.body s)
  | fn _ ih => exact ih (.fn s)
  | arg _ ih => exact ih (.arg s)

private theorem throughZero (path : Through edge (fun _ => True) sel i j) :
    i = 0 → j = 0 := by
  induction path with
  | refl => exact id
  | next _ _ e _ ih => intro h; exact ih (e.2.trans (congrArg Nat.pred h))

/-- A principal link cannot end at any lambda with a pending argument.
    The ancestor may be any closed raw term, including terms without a typing. -/
theorem noLinkToPending (bounded : RawBounded 0 M) (p : Occ M (.lam b)) (live : 0 < pending p) :
    ¬ Linked M i (vertex (Literal M) (embedSite p .result)) := by
  intro link
  obtain ⟨f,images⟩ := Q072CanonicalCut.factorSites (depthLaws bounded 0) deterministic
  obtain ⟨_,_,_,_,first,_,path⟩ := Q072CanonicalCut.mapLink f link
  have zero := throughZero path first.2.2.1.1
  rw [images,atSite] at zero
  change min (pending p) (capacity b + 1) = 0 at zero
  omega

private theorem pendingSelected (p : Occ M m) (live : 0 < pending p) :
    Selected M (vertex (Literal M) (embedSite p .result)) := by
  induction p with
  | here | arg => contradiction
  | fn p => exact .call ⟨_,_,p,rfl⟩
  | body p ih =>
    have prev : 0 < pending p := by change 0 < (pending p).pred at live; simp only [Nat.pred_eq_sub_one] at live; omega
    exact .result (ih prev) ⟨_,⟨_,p,rfl⟩,rfl⟩ (.site (Q062PrincipalGraph.liftArrowAt p .lam))

/-- Selection of the binder makes the syntactically supplied lambda a conflict. -/
theorem pendingConflict (p : Occ M (.lam b)) (live : 0 < pending p)
    (inside : Selected M (vertex (Literal M) (embedSite p .binder))) :
    ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M)
      (vertex (Literal M) (embedSite p .result)) (vertex (Literal M) (embedSite p .binder))
      (vertex (Literal M) (embedSite (.body p) .result)) :=
  ⟨⟨_,⟨_,p,rfl⟩,rfl⟩,pendingSelected p live,.site (Q062PrincipalGraph.liftArrowAt p .lam),inside⟩

/-- With only two reciprocal conflict heads, every lambda reached with a
    pending argument must bind an unselected class, even in a nested telescope. -/
theorem binderUnselected (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (ij : Linked M i j) (ji : Linked M j i) (p : Occ M (.lam b)) (live : 0 < pending p) :
    ¬ Selected M (vertex (Literal M) (embedSite p .binder)) := by
  intro inside
  have bounds := Q062PrincipalGraph.rawBoundedOfPositive pos
  let h := vertex (Literal M) (embedSite p .result)
  have bad := pendingConflict p live inside
  have hi : i ≠ h := fun eq => noLinkToPending bounds p live (eq ▸ ji)
  have hj : j ≠ h := fun eq => noLinkToPending bounds p live (eq ▸ ij)
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨vals,real⟩ := Q071Principal.realized (Literal M) (v := v) laws
  have ne : i ≠ j := by
    rintro rfl
    exact Q071ProducerEdges.noSelfLink (vals := vals) real ij
  obtain ⟨_,_,_,_,bi,bj,_⟩ := ij
  obtain ⟨x,y,only⟩ := two
  have ci := only bi
  have cj := only bj
  have ch := only bad
  grind

end Problem5.Work.Q075Origin
