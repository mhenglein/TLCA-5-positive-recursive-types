import Problem5.Work.Q072CanonicalCut
import Problem5.Work.Q073Triangle

namespace Problem5.Work.Q073Reduction

open Q013 (Beta renameTerm substTerm)
open Q001Basis (Steps)
open Q071ProducerEdges (Annotations FunctionalOn Need ConflictAt)
open Q071Principal (Literal Vertex Edge Producer Call Linked Selected)
open Q072CanonicalCut (MapTo)

private theorem renameAnn (ann : Annotations e prod use g m v)
    (keep : ∀ i a, g[i]? = some a → g'[r i]? = some a) :
    Annotations e prod use g' (renameTerm r m) v := by
  induction ann generalizing r g' with
  | var loc => exact .var (keep _ _ loc)
  | lam made edge _ ih =>
    refine .lam made edge (ih ?_)
    intro i a loc
    cases i with
    | zero => exact loc
    | succ i => exact keep _ _ loc
  | app called edge _ _ ihf ihu => exact .app called edge (ihf keep) (ihu keep)

/-- Substitute operands that carry the labels of their binders. -/
theorem substitution (ann : Annotations e prod use g m v)
    (env : ∀ i a, g[i]? = some a → Annotations e prod use g' (s i) a) :
    Annotations e prod use g' (substTerm s m) v := by
  induction ann generalizing s g' with
  | var loc => exact env _ _ loc
  | lam made edge _ ih =>
    refine .lam made edge (ih ?_)
    intro i a loc
    cases i with
    | zero => exact .var loc
    | succ i => exact renameAnn (env i a loc) (fun _ _ atI => atI)
  | app called edge _ _ ihf ihu => exact .app called edge (ihf env) (ihu env)

/-- Reduction keeps the original annotation's context, result label, arrows, calls and producers. -/
theorem subjectReduction (step : Beta m n)
    (ann : Annotations e prod use g m v) (det : FunctionalOn e prod) :
    Annotations e prod use g n v := by
  induction step generalizing g v with
  | root =>
    cases ann with
    | app _ outer fn arg =>
      cases fn with
      | lam made inner body =>
        obtain ⟨rfl,rfl⟩ := det made inner outer
        apply substitution body
        intro i a loc
        cases i with
        | zero => cases loc; exact arg
        | succ i => exact .var loc
  | lam _ ih =>
    cases ann with
    | lam made edge body => exact .lam made edge (ih body)
  | left _ ih =>
    cases ann with
    | app called edge fn arg => exact .app called edge (ih fn) arg
  | right _ ih =>
    cases ann with
    | app called edge fn arg => exact .app called edge fn (ih arg)

theorem annotationSteps (steps : Steps M N)
    (ann : Annotations e prod use g M v) (det : FunctionalOn e prod) :
    Annotations e prod use g N v := by
  induction steps with
  | refl => exact ann
  | next step _ ih => exact ih (subjectReduction step ann det)

private theorem annotationAt (ann : Annotations e prod use g M v) (p : Q062PrincipalGraph.Occ M T) :
    ∃ h w, Annotations e prod use h T w := by
  induction p with
  | here => exact ⟨g,v,ann⟩
  | body _ ih =>
    obtain ⟨_,_,parent⟩ := ih
    cases parent with
    | lam _ _ inner => exact ⟨_,_,inner⟩
  | fn _ ih =>
    obtain ⟨_,_,parent⟩ := ih
    cases parent with
    | app _ _ fn _ => exact ⟨_,_,fn⟩
  | arg _ ih =>
    obtain ⟨_,_,parent⟩ := ih
    cases parent with
    | app _ _ _ arg => exact ⟨_,_,arg⟩

/-- Every literal subterm of a reduct maps into the original closed term's graph. -/
theorem mapToAncestorAt (bound : Q062PrincipalGraph.RawBounded 0 M) (steps : Steps M N)
    (p : Q062PrincipalGraph.Occ N T) :
    Nonempty (MapTo T (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M))) := by
  have ann := Q071Principal.annotated (Literal M) (Q062PrincipalGraph.literalWellScoped bound)
    Q062PrincipalGraph.literalBinderLinks
  obtain ⟨_,_,sub⟩ := annotationAt (annotationSteps steps ann (Q071Principal.deterministic _)) p
  exact Q072CanonicalCut.factor sub (Q071Principal.deterministic _)

def Triangle (M : Term) : Prop :=
  ∃ i j k, Linked M i j ∧ Linked M j k ∧ Linked M i k

/-- Source positivity prevents even two corners of a reduct's subterm triangle from merging. -/
theorem triangleInAncestor (pos : Positive.HasType [] M ty) (steps : Steps M N)
    (p : Q062PrincipalGraph.Occ N T) (tri : Triangle T) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Linked M i j ∧ Linked M j k ∧ Linked M i k := by
  obtain ⟨f⟩ := mapToAncestorAt (Q062PrincipalGraph.rawBoundedOfPositive pos) steps p
  obtain ⟨i,j,k,ij,jk,ik⟩ := tri
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := Q071Principal.realized (Literal M) (v := v) laws
  have different {a b} (link : Linked M a b) : a ≠ b := by
    rintro rfl
    exact Q071ProducerEdges.noSelfLink (edge := Edge (Literal M)) (prod := Producer (Literal M))
      (sel := Selected M) (vals := values) (i := a) real link
  have p := Q072CanonicalCut.mapLink f ij
  have q := Q072CanonicalCut.mapLink f jk
  have r := Q072CanonicalCut.mapLink f ik
  exact ⟨_,_,_,different p,different q,different r,p,q,r⟩

def AtMostTwo (M : Term) : Prop :=
  ∃ x y : Vertex (Literal M), ∀ {i a b},
    ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) i a b → i = x ∨ i = y

/-- Any orientation of the links must be two-colorable throughout every reduction. -/
theorem twoColorsAt (pos : Positive.HasType [] M ty) (two : AtMostTwo M)
    (steps : Steps M N) (site : Q062PrincipalGraph.Occ N T) :
    ∃ color : Vertex (Literal T) → Bool, ∀ {i j}, Linked T i j → color i ≠ color j := by
  classical
  obtain ⟨x,y,cover⟩ := two
  obtain ⟨f⟩ := mapToAncestorAt (Q062PrincipalGraph.rawBoundedOfPositive pos) steps site
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := Q071Principal.realized (Literal M) (v := v) laws
  refine ⟨fun i => decide (f.map i = x),?_⟩
  intro i j e
  have p := Q072CanonicalCut.mapLink f e
  have different : f.map i ≠ f.map j := by
    intro same
    have loop : Linked M (f.map i) (f.map i) := same ▸ p
    exact Q071ProducerEdges.noSelfLink (edge := Edge (Literal M)) (prod := Producer (Literal M))
      (sel := Selected M) (vals := values) (i := f.map i) real loop
  obtain ⟨_,_,_,_,first,last,_⟩ := p
  have left := cover first
  have right := cover last
  by_cases hx : f.map i = x <;> by_cases hy : f.map j = x <;> simp_all

theorem triangleExcludesTwo (pos : Positive.HasType [] M ty) (steps : Steps M N)
    (site : Q062PrincipalGraph.Occ N T) (tri : Triangle T) : ¬ AtMostTwo M := by
  obtain ⟨i,j,k,ij,jk,ik,p,q,_⟩ := triangleInAncestor pos steps site tri
  rintro ⟨x,y,only⟩
  obtain ⟨_,_,_,_,head,_,_⟩ := p
  obtain ⟨_,_,_,_,middle,last,_⟩ := q
  have hi := only head
  have hj := only middle
  have hk := only last
  grind

/-- This condition on a fragment also makes sense when it refers to outer binders. -/
def ForcesTriangle (T : Term) : Prop :=
  ∀ {V : Type} {e : V → V → V → Prop} {prod use : V → Prop} {g : List V} {v : V},
    FunctionalOn e prod → Annotations e prod use g T v → Q073Triangle.Triangle e prod use

theorem forcedTriangleExcludesTwo (pos : Positive.HasType [] M ty) (steps : Steps M N)
    (site : Q062PrincipalGraph.Occ N T) (forced : ForcesTriangle T) : ¬ AtMostTwo M := by
  have ann := Q071Principal.annotated (Literal M)
    (Q062PrincipalGraph.literalWellScoped (Q062PrincipalGraph.rawBoundedOfPositive pos))
    Q062PrincipalGraph.literalBinderLinks
  have det : FunctionalOn (Edge (Literal M)) (Producer (Literal M)) :=
    Q071Principal.deterministic (Literal M)
  obtain ⟨_,_,atSite⟩ := annotationAt (annotationSteps steps ann det) site
  have tri : Triangle M := forced det atSite
  exact triangleExcludesTwo pos .refl .here tri

theorem excludesTwoTwoPrefix (pos : Positive.HasType [] M ty) (steps : Steps M N)
    (site : Q062PrincipalGraph.Occ N (.app Term.two Term.two)) : ¬ AtMostTwo M :=
  forcedTriangleExcludesTwo pos steps site (fun det ann => Q073Triangle.twoTwoTriangle det ann)

/-- The two tails may refer to surrounding binders. -/
theorem excludesDoubleCalls (pos : Positive.HasType [] M ty) (steps : Steps M N)
    (site : Q062PrincipalGraph.Occ N (.app (Q073Triangle.doubleCall t) (Q073Triangle.doubleCall u))) :
    ¬ AtMostTwo M :=
  forcedTriangleExcludesTwo pos steps site (fun det ann => Q073Triangle.doubleCallTriangle det ann)

theorem excludesNumeralPair (pos : Positive.HasType [] M ty) (steps : Steps M N)
    (hi : 2 ≤ i) (hj : 2 ≤ j)
    (site : Q062PrincipalGraph.Occ N (.app (Q010.numeral i) (Q010.numeral j))) : ¬ AtMostTwo M :=
  forcedTriangleExcludesTwo pos steps site (fun det ann => Q073Triangle.numeralPairTriangle i j hi hj det ann)

theorem cannotReduceTo22K (pos : Positive.HasType [] M ty) (two : AtMostTwo M) :
    ¬ Steps M Term.twoTwoK := fun steps => excludesTwoTwoPrefix pos steps (.fn .here) two

end Problem5.Work.Q073Reduction
