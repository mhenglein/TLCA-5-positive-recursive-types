import Problem5.Work.Q073Reduction

namespace Problem5.Work.Q075RedexSites

open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite ArrowAt RawScope)
open Q071Principal
open Q071ProducerEdges

private def rootMark (functionPosition : Bool) : Term → Bool
  | .lam _ => functionPosition
  | _ => false

private def mark (direct : Bool) : {m : Term} → Site m → Bool
  | m, .result => rootMark direct m
  | _, .binder => false
  | _, .body s => mark false s
  | _, .fn s => mark true s
  | _, .arg s => mark false s

private theorem bareRoot (m : Term) : mark false (.result : Site m) = false := by
  cases m <;> rfl

private theorem children {h a b : Site m} (edge : ArrowAt h a b) (direct : Bool) :
    mark direct a = false ∧ mark direct b = false := by
  induction edge generalizing direct with
  | lam => exact ⟨rfl, bareRoot _⟩
  | app => exact ⟨bareRoot _, rfl⟩
  | body _ ih => exact ih false
  | fn _ ih => exact ih true
  | arg _ ih => exact ih false

private def position (root : Bool) : {m : Term} → Occ M m → Bool
  | _, .here => root
  | _, .body _ => false
  | _, .fn _ => true
  | _, .arg _ => false

private theorem atOccurrence (p : Occ M m) (s : Site m) (top : Bool) :
    mark top (embedSite p s) = mark (position top p) s := by
  induction p with
  | here => rfl
  | body p ih => exact ih (.body s)
  | fn p ih => exact ih (.fn s)
  | arg p ih => exact ih (.arg s)

private theorem scopeBare {ss : List (Site M)} (scope : RawScope M p ss) :
    ∀ s ∈ ss, mark false s = false := by
  induction scope with
  | root => simp
  | body _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | mem
    · rw [atOccurrence]; rfl
    · exact ih _ mem
  | fn _ ih => exact ih
  | arg _ ih => exact ih

/-- Nontrivial identifications in the literal quotient involve only unmarked sites. -/
private theorem sameSites {s t : Site M} (eq : Same (Literal M) s t) :
    s = t ∨ (mark false s = false ∧ mark false t = false) := by
  induction eq with
  | refl => exact Or.inl rfl
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ ih jh =>
    rcases ih with rfl | a
    · exact jh
    · rcases jh with rfl | b
      · exact Or.inr a
      · exact Or.inr ⟨a.1,b.2⟩
  | binder link =>
    obtain ⟨i,p,ss,scope,loc,rfl⟩ := link
    refine Or.inr ⟨?_,scopeBare scope _ (List.mem_of_getElem? loc)⟩
    rw [atOccurrence]; rfl
  | input _ _ _ left right _ _ => exact Or.inr ⟨(children left false).1,(children right false).1⟩
  | output _ _ _ left right _ _ => exact Or.inr ⟨(children left false).2,(children right false).2⟩

abbrev redexSite (p : Occ M (.app (.lam body) arg)) : Site M :=
  embedSite (.fn p) .result

abbrev redexHead (p : Occ M (.app (.lam body) arg)) := vertex (Literal M) (redexSite p)

private theorem redexMarked (p : Occ M (.app (.lam body) arg)) :
    mark false (redexSite p) = true := atOccurrence (.fn p) .result false

/-- The immediately applied lambda is the sole syntax site in its principal class. -/
theorem redexClass {p : Occ M (.app (.lam body) arg)} {s : Site M}
    (eq : vertex (Literal M) s = redexHead p) : s = redexSite p := by
  rcases sameSites (Quotient.exact eq) with same | bare
  · exact same
  · simp [redexMarked p] at bare

/-- Neither child of any principal arrow can be this class. -/
theorem missesRedex (p : Occ M (.app (.lam body) arg))
    (edge : Edge (Literal M) v a b) : a ≠ redexHead p ∧ b ≠ redexHead p := by
  cases edge with
  | site raw =>
    obtain ⟨hin,hout⟩ := children raw false
    constructor
    · intro eq
      rw [redexClass eq, redexMarked p] at hin
      contradiction
    · intro eq
      rw [redexClass eq, redexMarked p] at hout
      contradiction

private theorem throughMisses (p : Occ M (.app (.lam body) arg))
    (path : Through (Edge (Literal M)) (Producer (Literal M)) (Selected M) a b)
    (start : a ≠ redexHead p) : b ≠ redexHead p := by
  induction path with
  | refl => exact start
  | next _ _ edge _ ih => exact ih (missesRedex p edge).2

/-- An immediate redex may start a link, but no link can end at its lambda. -/
theorem noIncoming (p : Occ M (.app (.lam body) arg)) (i : Vertex (Literal M)) :
    ¬ Linked M i (redexHead p) := by
  rintro ⟨_,_,_,_,src,_,path⟩
  exact throughMisses p path (missesRedex p src.2.2.1).1 rfl

/-- Every immediate redex in an exactly-two-head reciprocal example has an unselected operand. -/
theorem reciprocalForcesUnselected (p : Occ M (.app (.lam body) arg))
    (two : Q073Reduction.AtMostTwo M) (apart : i ≠ j)
    (ij : Linked M i j) (ji : Linked M j i) :
    ¬ Selected M (vertex (Literal M) (embedSite (.arg p) .result)) := by
  intro needed
  have raw := Q062PrincipalGraph.liftArrowAt p ArrowAt.app
  have direct : ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M)
      (redexHead p) (vertex (Literal M) (embedSite (.arg p) .result))
        (vertex (Literal M) (embedSite p .result)) :=
    ⟨⟨_,⟨body,.fn p,rfl⟩,rfl⟩,.call ⟨_,_,p,rfl⟩,.site raw,needed⟩
  have ni : redexHead p ≠ i := fun h => noIncoming p j (h ▸ ji)
  have nj : redexHead p ≠ j := fun h => noIncoming p i (h ▸ ij)
  obtain ⟨x,y,cover⟩ := two
  obtain ⟨_,_,_,_,first,last,_⟩ := ij
  have a := cover first
  have b := cover last
  have c := cover direct
  grind

end Problem5.Work.Q075RedexSites
