import Problem5.Work.Q062PrincipalGraph
import Problem5.Work.Q071ProducerEdges

namespace Problem5.Work.Q071Principal

open Q038SourceSemantics Q043ConsumerSets
open Q062PrincipalGraph (SiteLink ArrowAt Occ embedSite principalEqSound rawArrowOf liftArrowAt)
open Q071ProducerEdges (Annotations FunctionalOn Realized Link Need ConflictAt)

def LambdaSite {M : Term} (s : Site M) : Prop :=
  ∃ (b : Term) (p : Occ M (.lam b)), embedSite p .result = s

/-- Compare two pairs of arrow children only after their heads meet a lambda. -/
inductive Same {M : Term} (L : SiteLink M) : Site M → Site M → Prop where
  | refl (s) : Same L s s
  | symm : Same L s t → Same L t s
  | trans : Same L s t → Same L t u → Same L s u
  | binder : L.link s t → Same L s t
  | input : Same L s t → Same L s h → LambdaSite h →
      ArrowAt s a b → ArrowAt t c d → Same L a c
  | output : Same L s t → Same L s h → LambdaSite h →
      ArrowAt s a b → ArrowAt t c d → Same L b d

/-- Every equivalence satisfying the binder and producer rules identifies at least these pairs. -/
theorem least {L : SiteLink M} {R : Site M → Site M → Prop} (eqv : Equivalence R)
    (binds : ∀ {s t}, L.link s t → R s t)
    (decompose : ∀ {s t h a b c d}, R s t → R s h → LambdaSite h →
      ArrowAt s a b → ArrowAt t c d → R a c ∧ R b d)
    (eq : Same L s t) : R s t := by
  induction eq with
  | refl => exact eqv.refl _
  | symm _ ih => exact eqv.symm ih
  | trans _ _ ih jh => exact eqv.trans ih jh
  | binder link => exact binds link
  | input _ _ made left right ih jh => exact (decompose ih jh made left right).1
  | output _ _ made left right ih jh => exact (decompose ih jh made left right).2

/-- Every identification in the producer-only quotient holds in the full quotient. -/
theorem toFull {L : SiteLink M} (eq : Same L s t) : Q062PrincipalGraph.PrincipalEq L s t := by
  induction eq with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | binder link => exact .link link
  | input _ _ _ left right ih _ => exact .input ih left right
  | output _ _ _ left right ih _ => exact .output ih left right

def setoid (L : SiteLink M) : Setoid (Site M) where
  r := Same L
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩

abbrev Vertex (L : SiteLink M) := Quotient (setoid L)
def vertex (L : SiteLink M) (s : Site M) : Vertex L := Quotient.mk _ s

def Producer (L : SiteLink M) (i : Vertex L) : Prop :=
  ∃ h, LambdaSite h ∧ vertex L h = i

def Call (L : SiteLink M) (i : Vertex L) : Prop :=
  ∃ (f u : Term) (p : Occ M (.app f u)), vertex L (embedSite (.fn p) .result) = i

/-- Every lambda and every application contributes its actual arrow triple. -/
inductive Edge (L : SiteLink M) : Vertex L → Vertex L → Vertex L → Prop where
  | site (raw : ArrowAt s a b) : Edge L (vertex L s) (vertex L a) (vertex L b)

theorem deterministic (L : SiteLink M) : FunctionalOn (Edge L) (Producer L) := by
  rintro head a b c d ⟨h,made,atHead⟩ first second
  cases first with
  | @site s a b left =>
    generalize headEq : vertex L s = i at second
    cases second with
    | @site t c d right =>
      have st : Same L s t := Quotient.exact headEq
      have sh : Same L s h := Quotient.exact atHead.symm
      exact ⟨Quotient.sound (Same.input st sh made left right),
             Quotient.sound (Same.output st sh made left right)⟩

theorem realized (L : SiteLink M) (laws : RawLaws g M v) :
    ∃ val : Vertex L → Value, Realized (Edge L) val := by
  let val : Vertex L → Value := Quotient.lift v (fun _ _ eq => principalEqSound laws (toFull eq))
  refine ⟨val,?_⟩
  intro i a b edge
  cases edge with
  | site raw => exact rawArrowOf laws raw

/-- Build a literal annotation directly from binder sites, preserving each occurrence. -/
private theorem atOccurrence (L : SiteLink M)
    (inScope : Q062PrincipalGraph.WellScoped L) (binds : Q062PrincipalGraph.BinderLinks L)
    {m : Term} (p : Occ M m) {ss : List (Site M)} (stack : Q062PrincipalGraph.SiteScope L p ss) :
    Annotations (Edge L) (Producer L) (Call L) (ss.map (vertex L)) m (vertex L (embedSite p .result)) := by
  induction m generalizing ss with
  | var i =>
    obtain ⟨s,loc⟩ := inScope stack
    have same : vertex L (embedSite p .result) = vertex L s := Quotient.sound (Same.binder (binds stack loc))
    exact .var (by simp [List.getElem?_map,loc,same])
  | lam b ih =>
    refine .lam ⟨_,⟨b,p,rfl⟩,rfl⟩ (.site (liftArrowAt p ArrowAt.lam)) ?_
    exact ih (.body p) (.body stack)
  | app f u ihf ihu =>
    refine .app ⟨f,u,p,rfl⟩ (.site (liftArrowAt p ArrowAt.app)) ?_ ?_
    · exact ihf (.fn p) (.fn stack)
    · exact ihu (.arg p) (.arg stack)

theorem annotated (L : SiteLink M)
    (inScope : Q062PrincipalGraph.WellScoped L) (binds : Q062PrincipalGraph.BinderLinks L) :
    Annotations (Edge L) (Producer L) (Call L) [] M (vertex L (.result : Site M)) :=
  atOccurrence L inScope binds .here .root

abbrev Literal (M : Term) := Q062PrincipalGraph.literalSiteLink M
abbrev Selected (M : Term) := Need (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M))
abbrev Linked (M : Term) := Link (Edge (Literal M)) (Producer (Literal M)) (Selected M)

/-- The graph of the raw subject needs no separately supplied annotation or semantic assignment. -/
theorem closedNoLinks (h : Q062PrincipalGraph.RawBounded 0 M)
    (apart : ∀ i j, ¬Linked M i j) : ∃ t, Proper [] t ∧ SystemF [] [] M t :=
  Q071ProducerEdges.noLinkTyping
    (annotated _ (Q062PrincipalGraph.literalWellScoped h) Q062PrincipalGraph.literalBinderLinks)
    (deterministic _) apart

theorem closedOneConflict (pos : Positive.HasType [] M ty) (r : Vertex (Literal M))
    (only : ∀ {i a b}, ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) i a b → i = r) :
    ∃ t, Proper [] t ∧ SystemF [] [] M t := by
  obtain ⟨v,_,laws⟩ := rawAssignment (sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := realized (Literal M) (v := v) laws
  exact Q071ProducerEdges.oneConflictTyping (vals := values)
    (annotated _ (Q062PrincipalGraph.literalWellScoped (Q062PrincipalGraph.rawBoundedOfPositive pos))
      Q062PrincipalGraph.literalBinderLinks) (deterministic _) real only

theorem closedSeparator (pos : Positive.HasType [] M ty) (noTarget : ¬ Omega.Typable M) :
    ∃ i j, i ≠ j ∧ Linked M i j := by
  obtain ⟨v,_,laws⟩ := rawAssignment (sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := realized (Literal M) (v := v) laws
  exact Q071ProducerEdges.separatorNeedsProducerLink (vals := values)
    (annotated _ (Q062PrincipalGraph.literalWellScoped (Q062PrincipalGraph.rawBoundedOfPositive pos))
      Q062PrincipalGraph.literalBinderLinks) (deterministic _) real noTarget

/-- Closing all free variables reduces the original search to this graph condition. -/
theorem separationIffLinked : Target.Separation ↔
    ∃ (M : Term) (ty : Positive.Ty), Positive.HasType [] M ty ∧
      (¬ Omega.Typable M) ∧ ∃ i j, i ≠ j ∧ Linked M i j := by
  constructor
  · rintro ⟨m,⟨g,a,ok,typed⟩,noTarget⟩
    obtain ⟨t,closed⟩ := Q001Basis.closePositive typed ok
    have excluded : ¬ Omega.Typable (Q001Basis.closeTerm g.length m) :=
      fun target => noTarget (Q001Basis.openOfClosed target)
    exact ⟨_,t,closed,excluded,closedSeparator closed excluded⟩
  · rintro ⟨M,ty,source,noTarget,_⟩
    exact ⟨M,⟨[],ty,by simp,source⟩,noTarget⟩

end Problem5.Work.Q071Principal
