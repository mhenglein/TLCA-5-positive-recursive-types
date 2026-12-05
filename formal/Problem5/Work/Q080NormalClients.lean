import Problem5.Work.Q080DelayedHeads
import Problem5.Work.Q080NormalValue
import Problem5.Work.Q080PrefixContexts
import Problem5.Work.Q080NormalTelescopeSyntax

namespace Problem5.Work.Q080NormalClients

open Q038SourceSemantics (Site)
open Q071Principal (Literal Edge Call Producer Selected vertex)
open Q072CanonicalCut (Laws)
open Q076Contraction (slot operand)
open Q039LinearExpansion (Context redex)
open Q016Identity (nest)
open Q080NormalTelescopeSyntax (HeadAt binderSite)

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
  apply Q080HeadUse.callsOfLaws (Q080NormalTelescopeSyntax.bodyLaws supply) scope
  intro i v hi loc used
  let index := k-1-i
  have within : index < k := by dsimp [index]; omega
  have lookup := Q080NormalTelescopeSyntax.lookupBinder label g (i := index) within
  rw [show k-1-index = i by dsimp [index]; omega] at lookup
  have eq := Option.some.inj (loc.symm.trans lookup)
  have sel : Selected M (label (binderSite b k index)) := eq ▸ Q071ProducerEdges.Need.call used
  have matchIndex := (Q080NormalTelescopeSyntax.binderSelectedIff C head bound pos two yes within).mp sel
  dsimp [index] at matchIndex
  omega

private theorem nestAround (pre post : Nat) (b : Term) :
    nest (pre+1+post) b = nest pre (.lam (nest post b)) := by
  induction pre with
  | zero => simp [nest,Nat.succ_add]
  | succ pre ih => simpa only [Nat.succ_add,nest] using congrArg Term.lam ih


private theorem asDelayedHead (h : HeadAt j b) : Q080DelayedHeads.Head j b := by
  induction h with
  | var => exact .var
  | app _ ih => exact .app ih

private theorem leadingNest (k : Nat) (b : Term) : Q080DelayedHeads.leading k b = nest k b := by
  induction k with
  | zero => rfl
  | succ n ih => exact congrArg Term.lam ih

private theorem headIndex (h : HeadAt j b) : Q080HeadUse.headVar b = some j := by
  induction h with
  | var => rfl
  | app _ ih => exact ih

/-- A selected closed normal supplier works in its original redex, under any
    surrounding syntax and with any number of uses of the client parameter. -/
theorem closedNormalOriginal (C : Context) (normal : Q029NormalSpine.Normal W)
    (closed : Q001Basis.InScope 0 W)
    (pos : Positive.HasType [] (C.fill (redex client W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client W)))
    (yes : Selected (C.fill (redex client W)) (operand C client W)) :
    ∃ out, Q043ConsumerSets.Proper [] out ∧ Q043ConsumerSets.SystemF [] [] (C.fill (redex client W)) out := by
  obtain ⟨k,b,rfl,hn,hs,neutral⟩ := Q080NormalTelescopeSyntax.maximalPrefix W normal closed
  have sc : Q001Basis.InScope k b := by simpa using hs
  obtain ⟨j,lt,head⟩ := Q080NormalTelescopeSyntax.findHead hn sc neutral
  have allowed := allowedBody C head sc lt pos two yes
  let pre := k - 1 - j
  have len : pre+1+j = k := by dsimp [pre]; omega
  have split : nest k b = Q080DelayedHeads.leading pre (.lam (Q080DelayedHeads.leading j b)) := by
    rw [leadingNest,leadingNest,← nestAround,len]
  rw [split] at pos two yes ⊢
  apply Q080DelayedHeads.headOriginal C pre j (asDelayedHead head) pos two yes
    (Q078UnaryPackage.generalCaller (Q066NormalProjection.maxSpine b)
      (j + (Q066NormalProjection.maxSpine b - Q066NormalProjection.headArity b)))
  intro d g
  rw [leadingNest,leadingNest]
  apply Q080PrefixContexts.around
  intro dy gamma tail proper env
  have sc' : Q001Basis.InScope (pre+1+j) b := by rwa [len]
  have bodyEnv : Q080NormalValue.BodyEnv dy gamma (pre+1+j) j (Q066NormalProjection.maxSpine b) tail
      (fun i => i = j) := by
    intro i hi
    obtain ⟨a,loc,pr,matchHead⟩ := env i hi
    refine ⟨a,loc,?_⟩
    by_cases same : i = j
    · exact Or.inl ⟨same,matchHead same⟩
    · exact Or.inr (Or.inr ⟨same,same,pr⟩)
  obtain ⟨_,_,typed,shape⟩ := Q080NormalValue.normalBody hn allowed sc' (Nat.le_refl _) proper bodyEnv
  rwa [shape (headIndex head) rfl] at typed

end Problem5.Work.Q080NormalClients
