import Problem5.Work.Q075Origin

namespace Problem5.Work.Q075OriginTrees

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite RawScope RawBounded liftArrowAt)
open Q071Principal (Vertex Literal vertex Producer Edge Selected Linked)
open Q071ProducerEdges (Annotations FunctionalOn Through ConflictAt Link)
open Q075Origin (pending)

/-- A neutral head accepts any argument without becoming a producer. -/
inductive Tree where
  | neutral
  | arr (input output : Tree)

inductive Arrow : Tree → Tree → Tree → Prop where
  | neutral (a) : Arrow .neutral a .neutral
  | arr (a b) : Arrow (.arr a b) a b

def made : Tree → Prop
  | .neutral => False
  | .arr .. => True

private theorem determ : FunctionalOn Arrow made := by
  intro v a b x y prod first second
  cases first <;> cases second <;> simp_all [made]

private inductive Accepts : Tree → List Tree → Prop where
  | done : Accepts t []
  | more : Arrow t a b → Accepts b rest → Accepts t (a :: rest)

private theorem neutralAccepts (args : List Tree) : Accepts .neutral args := by
  induction args with
  | nil => exact .done
  | cons _ _ ih => exact .more (.neutral _) ih

private abbrev V (M : Term) := Vertex (Literal M)
private abbrev atSite (p : Occ M m) (s : Site m) := vertex (Literal M) (embedSite p s)

/-- The pending calls keep the ancestor's arrow premises and each actual argument's tree. -/
private inductive Calls (M : Term) : V M → List (V M × Tree) → Prop where
  | done : Calls M v []
  | more : Selected M v → Edge (Literal M) v a b → Calls M b rest →
      Calls M v ((a,t) :: rest)

private def contextOK (M : Term) (ss : List (Site M)) (ctx : List Tree) :=
  ∀ (i : Nat) (s : Site M), ss[i]? = some s → ∃ t : Tree, ctx[i]? = some t ∧ (Selected M (vertex (Literal M) s) → t = .neutral)

private theorem extend (ok : contextOK M ss ctx) (localOK : Selected M (vertex (Literal M) s) → t = .neutral) :
    contextOK M (s::ss) (t::ctx) := by
  intro i a loc
  cases i with
  | zero => cases loc; exact ⟨_,rfl,localOK⟩
  | succ i => exact ok i a loc

/-- Give the same raw term a finite-tree annotation while consuming its pending calls. -/
private theorem buildTrees (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (p : Occ M (.lam b)), 0 < pending p → ¬ Selected M (atSite p .binder))
    (p : Occ M m) (scope : RawScope M p ss) (ok : contextOK M ss ctx)
    (args : List (V M × Tree)) (count : args.length = pending p)
    (calls : Calls M (atSite p .result) args) :
    ∃ t, Annotations Arrow made (fun _ => True) ctx m t ∧ Accepts t (args.map Prod.snd) := by
  induction m generalizing ss ctx args with
  | var i =>
    obtain ⟨s,loc⟩ := Q062PrincipalGraph.rawScopeVarLookup bounded scope
    obtain ⟨t,atI,neutral⟩ := ok i s loc
    refine ⟨t,.var atI,?_⟩
    cases calls with
    | done => exact .done
    | more sel _ _ =>
      have same : atSite p .result = vertex (Literal M) s :=
        Quotient.sound (Q071Principal.Same.binder ⟨i,p,ss,scope,loc,rfl⟩)
      obtain rfl := neutral (same ▸ sel)
      exact neutralAccepts _
  | app f u ihf ihu =>
    obtain ⟨a,typedArg,_⟩ := ihu (.arg p) (.arg scope) ok [] rfl .done
    have hit := Edge.site (L := Literal M) (liftArrowAt p Q062PrincipalGraph.ArrowAt.app)
    have called : Selected M (atSite (.fn p) .result) := .call ⟨_,_,p,rfl⟩
    obtain ⟨t,typedFn,applyAll⟩ := ihf (.fn p) (.fn scope) ok
      ((atSite (.arg p) .result,a)::args) (by simp [pending,count]) (.more called hit calls)
    cases applyAll with
    | more step tail => exact ⟨_,.app trivial step typedFn typedArg,tail⟩
  | lam b ih =>
    have hit := Edge.site (L := Literal M) (liftArrowAt p Q062PrincipalGraph.ArrowAt.lam)
    have prod : Producer (Literal M) (atSite p .result) := ⟨_,⟨_,p,rfl⟩,rfl⟩
    cases calls with
    | done =>
      obtain ⟨t,body,_⟩ := ih (.body p) (.body scope) (extend ok (t := .neutral) (fun _ => rfl))
        [] (by simp [pending, ←count]) .done
      exact ⟨Tree.arr .neutral t,.lam trivial (.arr _ _) body,.done⟩
    | @more _ a v tail x _ head rest =>
      obtain ⟨sameA,sameB⟩ := Q071Principal.deterministic _ prod hit head
      have cold := quiet p (by rw [←count]; simp)
      obtain ⟨t,body,remaining⟩ := ih (.body p) (.body scope)
        (extend ok (t := x) (fun sel => (cold sel).elim)) tail
        (by simp [pending, ←count]) (by change Calls M (vertex (Literal M) (embedSite p (.body .result))) tail; rw [sameB]; exact rest)
      exact ⟨Tree.arr x t,.lam trivial (.arr _ _) body,.more (.arr _ _) remaining⟩

/-- The literal term has a finite arrow-tree annotation when every supplied binder is unselected. -/
theorem quietAnnotation (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (p : Occ M (.lam b)), 0 < pending p →
      ¬ Selected M (vertex (Literal M) (embedSite p .binder))) :
    ∃ t, Annotations Arrow made (fun _ => True) [] M t := by
  obtain ⟨t,ann,_⟩ := buildTrees bounded quiet (.here : Occ M M) .root
    (ctx := []) (by intro i s h; simp at h) [] rfl .done
  exact ⟨t,ann⟩

private theorem down (p : Through Arrow made sel i j) : sizeOf j ≤ sizeOf i := by
  induction p with
  | refl => exact Nat.le_refl _
  | next prod _ hit _ ih => cases hit <;> simp_all [made] <;> omega

private theorem decreases (h : Link Arrow made sel i j) : sizeOf j < sizeOf i := by
  obtain ⟨a,b,_,_,bad,_,path⟩ := h
  obtain ⟨prod,_,hit,_⟩ := bad
  have le := down path
  cases hit <;> simp_all [made] <;> omega

/-- If every syntactically supplied binder is unselected, all principal links
    strictly decrease one common natural-number measure. -/
theorem rankedIfQuiet (bounded : RawBounded 0 M)
    (quiet : ∀ {b} (p : Occ M (.lam b)), 0 < pending p →
      ¬ Selected M (vertex (Literal M) (embedSite p .binder))) :
    ∃ rank : Vertex (Literal M) → Nat, ∀ {i j}, Linked M i j → rank j < rank i := by
  obtain ⟨_,ann⟩ := quietAnnotation bounded quiet
  obtain ⟨f⟩ := Q072CanonicalCut.factor ann determ
  exact ⟨fun i => sizeOf (f.map i), fun h => decreases (Q072CanonicalCut.mapLink f h)⟩

/-- Every directed cycle on a closed raw subject requires a literal conflicting
    lambda with no incoming link at all. The new head is outside the cycle. -/
theorem cycleForcesOrigin (bounded : RawBounded 0 M) (cycle : Relation.TransGen (Linked M) i i) :
    ∃ (b : Term) (p : Occ M (.lam b)), 0 < pending p ∧
      ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M)
        (vertex (Literal M) (embedSite p .result)) (vertex (Literal M) (embedSite p .binder))
        (vertex (Literal M) (embedSite (.body p) .result)) ∧
      ∀ j, ¬ Linked M j (vertex (Literal M) (embedSite p .result)) := by
  classical
  apply Classical.byContradiction
  intro absent
  have quiet {b} (p : Occ M (.lam b)) (live : 0 < pending p) :
      ¬ Selected M (atSite p .binder) := fun inside =>
    absent ⟨b,p,live,Q075Origin.pendingConflict p live inside,fun _ => Q075Origin.noLinkToPending bounded p live⟩
  obtain ⟨rank,drop⟩ := rankedIfQuiet bounded quiet
  have drops {a b} (path : Relation.TransGen (Linked M) a b) : rank b < rank a := by
    induction path with
    | single e => exact drop e
    | tail _ e ih => exact Nat.lt_trans (drop e) ih
  exact Nat.lt_irrefl _ (drops cycle)

/-- A closed positive term with at most two principal conflict heads has no
    pair of opposite links on its literal producer-only quotient. -/
theorem noReciprocal (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (forward : Linked M i j) : ¬ Linked M j i := by
  intro backward
  obtain ⟨rank,drop⟩ := rankedIfQuiet (Q062PrincipalGraph.rawBoundedOfPositive pos)
    (Q075Origin.binderUnselected pos two forward backward)
  exact (Nat.lt_asymm (drop forward) (drop backward))

end Problem5.Work.Q075OriginTrees
