import Problem5.Work.Q075OriginTrees
import Problem5.Work.Q068Height

namespace Problem5.Work.Q068Shape

open Q071Principal
open Q071ProducerEdges (ConflictAt)
open Q073Reduction (AtMostTwo)

private theorem endpoints (cover : ∀ {i a b}, ConflictAt (Edge (Literal M)) (Producer (Literal M))
    (Selected M) i a b → i = x ∨ i = y) (path : Linked M r s) :
    (r = x ∨ r = y) ∧ (s = x ∨ s = y) := by
  obtain ⟨_,_,_,_,first,last,_⟩ := path
  exact ⟨cover first,cover last⟩

/-- A single link determines every ordered endpoint pair in the two-conflict fragment. -/
theorem onlyDirection (pos : Positive.HasType [] M ty) (two : AtMostTwo M) (base : Linked M i j) :
    i ≠ j ∧ ∀ r s, Linked M r s ↔ r = i ∧ s = j := by
  have apart {x y} (path : Linked M x y) : x ≠ y := by
    rintro rfl
    exact Q075OriginTrees.noReciprocal pos two path path
  have ij := apart base
  have noBack := Q075OriginTrees.noReciprocal pos two base
  obtain ⟨x,y,cover⟩ := two
  have bound := endpoints cover base
  refine ⟨ij,?_⟩
  intro r s
  constructor
  · intro actual
    have different := apart actual
    have fromTo := endpoints cover actual
    grind
  · rintro ⟨rfl,rfl⟩
    exact base

/-- The graph-only grading now applies directly to the positive raw term. -/
theorem graded (pos : Positive.HasType [] M ty) (two : AtMostTwo M) (base : Linked M p q) :
    ∃ level : Vertex (Literal M) → Nat,
      Q068Height.Grading (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)) level := by
  have copy := base
  obtain ⟨_,_,_,_,pConflict,qConflict,_⟩ := copy
  have apart := (onlyDirection pos two base).1
  obtain ⟨x,y,cover⟩ := two
  have bounds := endpoints cover base
  refine ⟨_,Q068Height.threeLevelGrading
    (p := p) (q := q) ⟨apart,⟨_,_,pConflict⟩,⟨_,_,qConflict⟩,?_,?_,base,?_⟩⟩
  · intro i a b bad
    have e := cover bad
    grind
  · intro i loop
    exact Q075OriginTrees.noReciprocal pos ⟨x,y,cover⟩ loop loop
  · exact Q075OriginTrees.noReciprocal pos ⟨x,y,cover⟩ base

/-- Throughout reduction, at every subterm, two conflict links cannot be taken in succession. -/
theorem noChainAt (pos : Positive.HasType [] M ty) (two : AtMostTwo M)
    (steps : Q001Basis.Steps M N) (site : Q062PrincipalGraph.Occ N T)
    (first : Linked T i j) : ¬ Linked T j k := by
  intro second
  obtain ⟨f⟩ := Q073Reduction.mapToAncestorAt (Q062PrincipalGraph.rawBoundedOfPositive pos) steps site
  obtain ⟨apart,only⟩ := onlyDirection pos two (Q072CanonicalCut.mapLink f first)
  exact apart ((only _ _).mp (Q072CanonicalCut.mapLink f second)).1.symm

/-- Two roles orient all the links in every reduct subterm, even if the number of heads changes. -/
theorem orientedAt (pos : Positive.HasType [] M ty) (two : AtMostTwo M)
    (steps : Q001Basis.Steps M N) (site : Q062PrincipalGraph.Occ N T) :
    ∃ source : Vertex (Literal T) → Prop, ∀ {i j}, Linked T i j → source i ∧ ¬ source j := by
  refine ⟨fun i => ∃ j, Linked T i j,?_⟩
  intro i j path
  refine ⟨⟨j,path⟩,?_⟩
  rintro ⟨k,next⟩
  exact noChainAt pos two steps site path next

end Problem5.Work.Q068Shape
