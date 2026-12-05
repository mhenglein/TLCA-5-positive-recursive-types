import Problem5.Work.Q081HeadScopes
import Problem5.Work.Q081Independent

namespace Problem5.Work.Q081IndependentClients

open Q016Identity (nest)
open Q039LinearExpansion (Context redex)
open Q062PrincipalGraph (Occ RawBounded embedSite)
open Q062SpineReplay (apps)
open Q071Principal (Literal vertex Selected Linked)
open Q076Contraction (operand holeOcc atHole follow)
open Q043ConsumerSets (Proper SystemF)
open Q081HeadScopes (belowPrefix spineSites)

/-- The arguments of a variable-headed supplier may contain arbitrary internal redexes.
    Syntactic closure of the arguments supplies every required target typing. -/
theorem closedArgumentsOriginal (C : Context) (us : List Term) (lt : j < k)
    (closed : ∀ u ∈ us, RawBounded 0 u)
    (pos : Positive.HasType [] (C.fill (redex client (nest k (apps (.var j) us)))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (nest k (apps (.var j) us)))))
    (needed : Selected _ (operand C client (nest k (apps (.var j) us)))) :
    ∃ out, Proper [] out ∧ SystemF [] [] (C.fill (redex client (nest k (apps (.var j) us)))) out := by
  let b := apps (.var j) us
  let W := nest k b
  let M := C.fill (redex client W)
  let root := holeOcc (redex client W) C
  have yes : Selected M (vertex (Literal M) (embedSite (.arg root) .result)) := by
    simpa only [embedSite,root,atHole] using needed
  rcases Q081InnerQuiet.originalOrClosedParts pos two root yes with typed | parts
  · exact typed
  let body := belowPrefix b k (.here : Occ W W)
  obtain ⟨ss,inside⟩ := Q072CanonicalCut.scopeAt (follow (.arg root) body)
  obtain ⟨_,sites⟩ := spineSites us body (.arg root) inside
  have supplied : ∀ u ∈ us, ∀ {d g}, ∃ t, Proper d t ∧ SystemF d g u t := by
    intro u mem d g
    obtain ⟨f,q,_⟩ := sites u mem
    obtain ⟨t,pr,hu⟩ := parts (.arg q) (closed u mem)
    exact ⟨t,pr _,hu⟩
  let pre := k-1-j
  have len : pre+1+j = k := by dsimp [pre]; omega
  have split : nest k b = Q080DelayedHeads.leading pre (.lam (Q080DelayedHeads.leading j b)) := by
    rw [Q080DelayedHeads.leadingNest,Q080DelayedHeads.leadingNest,← Q080NormalClients.nestAround,len]
  change Positive.HasType [] (C.fill (redex client (nest k b))) ty at pos
  change Q073Reduction.AtMostTwo (C.fill (redex client (nest k b))) at two
  change Selected _ (operand C client (nest k b)) at needed
  change ∃ t, Proper [] t ∧ SystemF [] [] (C.fill (redex client (nest k b))) t
  rw [split] at pos two needed ⊢
  exact Q081Independent.leadingUnaryOriginal C client pre j us us.length rfl pos two needed supplied

end Problem5.Work.Q081IndependentClients
