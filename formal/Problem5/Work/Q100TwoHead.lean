import Problem5.Work.Q100ExternalTerminal
import Problem5.Work.Q096InternalHead
import Problem5.Work.Q097GuardedForm

namespace Problem5.Work.Q100TwoHead

open Q039LinearExpansion (redex Context)
open Q043ConsumerSets (Proper SystemF)
open Q062PrincipalGraph (Occ embedSite)
open Q071Principal Q071ProducerEdges
open Q073Reduction (AtMostTwo)
open Q076Contraction (operand holeOcc)
open Q084SupplierSpine (binding)
open Q098FramePaths (Facts)

/-- To cover all closed positive two-head terms, it suffices to type explicit
    suppliers whose unreduced terminal variable comes from the outer scope. -/
theorem ofExternal
    (external : ∀ (C : Context) (b W : Term) (ty : Positive.Ty) (i : Nat),
      let n := C.fill (redex b W)
      Positive.HasType [] n ty → AtMostTwo n → Selected n (operand C b W) →
      binding W 0 = .outside i → ∃ z, Proper [] z ∧ SystemF [] [] n z)
    (pos : Positive.HasType [] m t) (two : AtMostTwo m) :
    ∃ z, Proper [] z ∧ SystemF [] [] m z := by
  apply Q097GuardedForm.strictOfExplicit _ pos two
  intro C b W ty n source small _ needed _
  cases hb : binding W 0 with
  | outside i => exact external C b W ty i source small needed hb
  | frame j => exact Q096InternalHead.original C hb source small needed
  | supplied =>
    classical
    by_cases link : ∃ v w, Linked n v w
    · obtain ⟨v,w,edge⟩ := link
      let q := holeOcc (redex b W) C
      have atQ : Selected n (vertex (Literal n) (embedSite (.arg q) .result)) := by
        simpa only [q,n,operand,embedSite,Q076Contraction.atHole] using needed
      have facts : Facts (.arg q) := ⟨Q062PrincipalGraph.rawBoundedOfPositive source,
        fun p live => Q081InnerQuiet.innerQuiet source small edge q atQ p live⟩
      obtain ⟨ss,sc⟩ := Q072CanonicalCut.scopeAt q
      have term := Q100ExternalTerminal.source facts (.here : Occ W W) (.arg sc) atQ
      change (match binding W 0 with | .outside i => _ | .supplied => False | .frame _ => True) at term
      rw [hb] at term
      exact term.elim
    · exact closedNoLinks (Q062PrincipalGraph.rawBoundedOfPositive source) (fun i j h => link ⟨i,j,h⟩)

end Problem5.Work.Q100TwoHead
