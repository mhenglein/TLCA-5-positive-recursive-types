import Problem5.Work.Q080DelayedHeads
import Problem5.Work.Q080HeadUse
import Problem5.Work.Q080NormalTelescopeSyntax

namespace Problem5.Work.Q080NormalClients

open Q038SourceSemantics (Site)
open Q071Principal (Literal Edge Call Producer Selected vertex)
open Q072CanonicalCut (Laws)
open Q076Contraction (slot operand)
open Q039LinearExpansion (Context redex)
open Q016Identity (nest)
open Q080NormalTelescope (HeadAt binderSite)

/-- All outer parameters other than the returned one may be used freely as values. -/
theorem allowedBody (C : Context) (head : HeadAt j b) (scope : Q001Basis.InScope k b)
    (bound : j < k) (pos : Positive.HasType [] (C.fill (redex client (nest k b))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (nest k b))))
    (yes : Selected (C.fill (redex client (nest k b))) (operand C client (nest k b))) :
    Q080HeadUse.CallsAllowed (fun i => i = j) b := by
  let M := C.fill (redex client (nest k b))
  let W := nest k b
  let label : Site W → Q071Principal.Vertex (Literal M) := fun s => vertex (Literal M) (slot C (.arg s))
  have old := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) .here .root
  obtain ⟨g,rules⟩ := Q076Contraction.lawsInHole C old
  have supply : Laws (Edge (Literal M)) (Producer (Literal M)) (Call (Literal M)) g W label := rules.2.2.2
  apply Q080HeadUse.callsOfLaws (Q080NormalTelescope.bodyLaws supply) scope
  intro i v hi loc used
  let index := k-1-i
  have within : index < k := by dsimp [index]; omega
  have lookup := Q080NormalTelescope.lookupBinder label g (i := index) within
  rw [show k-1-index = i by dsimp [index]; omega] at lookup
  have eq := Option.some.inj (loc.symm.trans lookup)
  have sel : Selected M (label (binderSite b k index)) := eq ▸ Q071ProducerEdges.Need.call used
  have matchIndex := (Q080NormalTelescope.binderSelectedIff C head bound pos two yes within).mp sel
  dsimp [index] at matchIndex
  omega

private theorem nestAround (pre post : Nat) (b : Term) :
    nest (pre+1+post) b = nest pre (.lam (nest post b)) := by
  induction pre with
  | zero => simp [nest,Nat.succ_add]
  | succ pre ih => simpa only [Nat.succ_add,nest] using congrArg Term.lam ih

end Problem5.Work.Q080NormalClients
