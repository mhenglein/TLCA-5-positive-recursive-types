import Problem5.Work.Q100FrameRoute
import Problem5.Work.Q075OriginTrees

namespace Problem5.Work.Q100RepeatedInput

open Q039LinearExpansion (redex)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal Q071ProducerEdges
open Q075RedexSites (redexHead)
open Q084SupplierSpine (Frame frames)
open Q098FramePaths (lab)
open Q100FrameRoute (Trace)

private theorem atIndex {V : Type} {e : V → V → V → Prop} {p u : V → Prop} {h : V}
    {ts : List (Frame V)} {v : V} {t : Frame V} {i : Nat}
    (trace : Trace e (fun v => p v ∧ v ≠ h) v ts) (yes : Need e p u v)
    (atI : ts[i]? = some t) : Through e p (Need e p u) v t.head ∧ p t.head ∧
      t.head ≠ h ∧ Need e p u t.head ∧ e t.head t.input t.body := by
  induction trace generalizing i with
  | nil => simp at atI
  | cons made step _ ih =>
    cases i with
    | zero => cases atI; exact ⟨.refl,made.1,made.2,yes,step⟩
    | succ i =>
      obtain ⟨path,rest⟩ := ih (.result yes made.1 step) atI
      exact ⟨.next made.1 yes step path,rest⟩

/-- The input of any selected frame on this spine is an unconflicted class
    distinct from both conflict heads, even after earlier ordinary frames. -/
theorem away {M : Term} {ss : List (Q038SourceSemantics.Site M)} {i : Nat} {t : Frame (Vertex (Literal M))} (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (q : Occ M (redex b W)) (sc : RawScope M q ss)
    (sel : Selected M (vertex (Literal M) (embedSite (.arg q) .result)))
    (atI : (frames 0 (lab (.arg q) (.here : Occ W W)))[i]? = some t)
    (chosen : Selected M t.input) :
    t.input ≠ t.head ∧ t.input ≠ redexHead q ∧
    ¬ ∃ a b, ConflictAt (Edge (Literal M)) (Producer (Literal M)) (Selected M) t.input a b := by
  have trace := Q100FrameRoute.atSupplier pos q sc
  obtain ⟨path,made,diff,need,arrow⟩ := atIndex trace sel atI
  let L := Literal M
  let C := ConflictAt (Edge L) (Producer L) (Selected M)
  have cf : C t.head t.input t.body := ⟨made,need,arrow,chosen⟩
  have outer : C (redexHead q) (vertex L (embedSite (.arg q) .result)) (vertex L (embedSite q .result)) :=
    ⟨⟨_,⟨_,.fn q,rfl⟩,rfl⟩,.call ⟨_,_,q,rfl⟩,.site (Q062PrincipalGraph.liftArrowAt q .app),sel⟩
  have forward : Linked M (redexHead q) t.head := ⟨_,_,_,_,outer,cf,path⟩
  have offHead : t.input ≠ t.head := by
    intro eq
    have self : Linked M t.head t.head := ⟨_,_,_,_,cf,cf,eq ▸ Through.refl⟩
    exact Q075OriginTrees.noReciprocal pos two self self
  have offOuter : t.input ≠ redexHead q := by
    intro eq
    have back : Linked M t.head (redexHead q) := ⟨_,_,_,_,cf,outer,eq ▸ Through.refl⟩
    exact Q075OriginTrees.noReciprocal pos two forward back
  refine ⟨offHead,offOuter,?_⟩
  rintro ⟨a,b,other⟩
  obtain ⟨x,y,cover⟩ := two
  have a := cover outer
  have b := cover cf
  have c := cover other
  grind only

end Problem5.Work.Q100RepeatedInput
