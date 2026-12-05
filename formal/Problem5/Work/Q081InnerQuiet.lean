import Problem5.Work.Q076Contraction
import Problem5.Work.Q077PendingSites

namespace Problem5.Work.Q081InnerQuiet

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite RawBounded)
open Q071Principal (Literal Selected Linked vertex)
open Q075Origin (pending)
open Q076Contraction (follow atFollow)
open Q043ConsumerSets (SystemF Proper)

private theorem embedInj (p : Occ M m) : Function.Injective (embedSite p) := by
  induction p with
  | here => exact fun _ _ h => h
  | body _ ih => exact fun _ _ h => Site.body.inj (ih h)
  | fn _ ih => exact fun _ _ h => Site.fn.inj (ih h)
  | arg _ ih => exact fun _ _ h => Site.arg.inj (ih h)

/-- Looking at an occurrence in a larger term can only add pending arguments. -/
theorem pendingLe (p : Occ M u) (q : Occ u b) : pending q ≤ pending (follow p q) := by
  induction q with
  | here => exact Nat.zero_le _
  | body _ ih => exact Nat.pred_le_pred ih
  | fn _ ih => exact Nat.succ_le_succ ih
  | arg => exact Nat.le_refl 0

/-- The size of the original term uniformly bounds every still-pending spine. -/
theorem pendingBudget (p : Occ M m) :
    pending p + Q039LinearExpansion.nodes m ≤ Q039LinearExpansion.nodes M := by
  induction p with
  | here => simp [pending]
  | body _ ih => simp only [pending,Q039LinearExpansion.nodes,Nat.pred_eq_sub_one] at *; omega
  | fn _ ih => simp only [pending,Q039LinearExpansion.nodes] at *; omega
  | arg _ ih => simp only [pending,Q039LinearExpansion.nodes] at *; omega

/-- Selection on a literal subterm lifts to the same physical site in the whole term. -/
theorem selectedAt (bound : RawBounded 0 M) (p : Occ M u) (s : Site u)
    (h : Selected u (vertex (Literal u) s)) :
    Selected M (vertex (Literal M) (embedSite p s)) := by
  obtain ⟨ss,scope⟩ := Q072CanonicalCut.scopeAt p
  obtain ⟨f,images⟩ := Q072CanonicalCut.factorSites (Q076Contraction.lawsAt bound p scope)
    (Q071Principal.deterministic _)
  have mapped := Q072CanonicalCut.mapNeed f h
  rwa [images] at mapped

/-- Any lambda inside the selected operand that consumes a static argument
    has an unselected binder. This includes nonnormal and open operands. -/
theorem innerQuiet (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i j) (root : Occ M (.app (.lam client) W))
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)))
    (q : Occ W (.lam b)) (live : 0 < pending (follow (.arg root) q)) :
    ¬ Selected M (vertex (Literal M) (embedSite (follow (.arg root) q) .binder)) := by
  intro used
  let l := Literal M
  have made : Q071Principal.Producer l (vertex l (embedSite (.fn root) .result)) :=
    ⟨_,⟨client,.fn root,rfl⟩,rfl⟩
  have eq := (Q071Principal.deterministic l made
    (.site (Q062PrincipalGraph.liftArrowAt (.fn root) .lam))
    (.site (Q062PrincipalGraph.liftArrowAt root .app))).1
  have headUsed : Selected M (vertex l (embedSite (.fn root) .binder)) := eq.symm ▸ need
  have same := Q077PendingSites.oneSuppliedSite pos two edge (follow (.arg root) q) (.fn root)
    live (Nat.zero_lt_succ _) used headUsed
  rw [atFollow] at same
  have clash := embedInj root same
  cases clash


/-- In its own graph, each operand subterm also has only unselected statically supplied binders. -/
theorem quietInside (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i j) (root : Occ M (.app (.lam client) W))
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)))
    (part : Occ W u) :
    ∀ {b} (q : Occ u (.lam b)), 0 < pending q →
      ¬ Selected u (vertex (Literal u) (embedSite q .binder)) := by
  intro b q live used
  let whole := follow (.arg root) part
  have mapped := selectedAt (Q062PrincipalGraph.rawBoundedOfPositive pos) whole _ used
  have quiet := innerQuiet pos two edge root need (follow part q)
    (Nat.lt_of_lt_of_le live (Nat.le_trans (pendingLe part q) (pendingLe (.arg root) (follow part q))))
  apply quiet
  simpa only [whole,atFollow] using mapped


/-- A closed subterm anywhere inside the selected operand of a linked two-head
    term has an ordinary System F typing, even if it contains internal redexes. -/
theorem closedInside (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (edge : Linked M i j) (root : Occ M (.app (.lam client) W))
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)))
    (part : Occ W u) (closed : RawBounded 0 u) :
    ∃ t, (∀ d, Proper d t) ∧ ∀ {d g}, SystemF d g u t := by
  exact Q068Quiet.quietUniform closed (quietInside pos two edge root need part)

/-- In any counterexample, every closed subterm of a selected redex operand has
    a single strict System F type that works in arbitrary ambient contexts. -/
theorem originalOrClosedParts (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (root : Occ M (.app (.lam client) W))
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result))) :
    (∃ t, Proper [] t ∧ SystemF [] [] M t) ∨
    (∀ {u} (_ : Occ W u), RawBounded 0 u → ∃ t, (∀ d, Proper d t) ∧ ∀ {d g}, SystemF d g u t) := by
  classical
  by_cases link : ∃ i j, Linked M i j
  · obtain ⟨i,j,edge⟩ := link
    exact Or.inr (fun part closed => closedInside pos two edge root need part closed)
  · exact Or.inl (Q071Principal.closedNoLinks (Q062PrincipalGraph.rawBoundedOfPositive pos)
      (fun i j edge => link ⟨i,j,edge⟩))

end Problem5.Work.Q081InnerQuiet
