import Problem5.Work.Q098ExternalSupplier

namespace Problem5.Work.Q100FrameRoute

open Q038SourceSemantics (Site)
open Q039LinearExpansion (redex)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal Q071ProducerEdges Q072CanonicalCut
open Q075RedexSites (redexHead)
open Q076Contraction (lawsAt)
open Q084SupplierSpine (Frame frames)
open Q098ExternalSupplier (Queued)
open Q098FramePaths (lab)

/-- Consecutive unmatched frames follow actual produced edges, with any
    pending applications reconciled. Each frame retains its input vertex. -/
inductive Trace {V : Type} (edge : V → V → V → Prop) (prod : V → Prop) : V → List (Frame V) → Prop where
  | nil : Trace edge prod v []
  | cons : prod h → edge h a b → Trace edge prod b ts → Trace edge prod h (⟨h,a,b⟩ :: ts)

theorem ofLaws {l : Site m → V} (ls : Laws e p u g m l) (det : FunctionalOn e p)
    (stack : Queued e (l .result) xs r) : Trace e p r (frames xs.length l) := by
  induction m generalizing xs r g with
  | var => exact .nil
  | app f u hf _ => exact hf ls.2.2.1 (.cons ls.2.1 stack)
  | lam b ih =>
    cases xs with
    | nil =>
      cases stack
      exact .cons ls.1 ls.2.1 (ih ls.2.2 .nil)
    | cons x xs =>
      cases stack with
      | cons edge tail =>
        obtain ⟨_,eq⟩ := det ls.1 ls.2.1 edge
        exact ih ls.2.2 (eq.symm ▸ tail)

/-- The trace still holds after deleting the client's supplied redex head. -/
theorem atSupplier (pos : Positive.HasType [] M ty) (q : Occ M (redex b W)) (sc : RawScope M q ss) :
    let l := lab (.arg q) (.here : Occ W W)
    Trace (Edge (Literal M)) (fun v => Producer (Literal M) v ∧ v ≠ redexHead q)
      (l .result) (frames 0 l) := by
  let l := lab (.arg q) (.here : Occ W W)
  have ls := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) (.arg q) (.arg sc)
  have away (s : Site W) : l s ≠ redexHead q := by
    intro eq
    have no := Q081InnerQuiet.embedInj q (Q075RedexSites.redexClass eq)
    cases no
  have pruned := Q098ExternalSupplier.prune (l := l) ls away
    (fun v h => show Selected M v from Need.call h)
  exact ofLaws pruned (fun made => deterministic _ made.1) .nil

end Problem5.Work.Q100FrameRoute
