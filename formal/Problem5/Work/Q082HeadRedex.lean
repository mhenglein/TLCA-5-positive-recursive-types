import Problem5.Work.Q081InnerQuiet
import Problem5.Work.Q080NormalTelescopeSyntax

namespace Problem5.Work.Q082HeadRedex

open Q016Identity (nest)
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q062PrincipalGraph (Occ embedSite)
open Q043ConsumerSets (Proper SystemF)
open Q071Principal (Literal vertex Selected Linked)
open Q071ProducerEdges (Need)
open Q072CanonicalCut (Laws)
open Q076Contraction (operand holeOcc atHole follow)
open Q080NormalTelescopeSyntax (HeadAt)

private theorem headNeed (head : HeadAt i b) {l : Site b → V} (laws : Laws e p u g b l)
    (lookup : g[i]? = some a) (need : Need e p u (l .result)) : Need e p u a := by
  induction head with
  | var => exact Option.some.inj (laws.symm.trans lookup) ▸ need
  | app _ ih => exact ih laws.2.2.1 (.call laws.1)

private theorem underPrefix (k i : Nat) (head : HeadAt (i+k) b) {l : Site (nest k b) → V}
    (laws : Laws e p u g (nest k b) l) (lookup : g[i]? = some a) (need : Need e p u (l .result)) :
    Need e p u a := by
  induction k generalizing g i with
  | zero => exact headNeed head laws lookup need
  | succ k ih =>
    apply ih (i+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using head)
      laws.2.2 (by exact lookup) (.result need laws.1 laws.2.1)

/-- If the inner redex returns its supplied parameter at the head of its body,
    the outer selected redex cannot belong to any linked positive two-head term. -/
theorem noLink (C : Context) (k : Nat) (head : HeadAt k b)
    (pos : Positive.HasType [] (C.fill (redex client (redex (nest k b) u))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (redex (nest k b) u))))
    (needed : Selected _ (operand C client (redex (nest k b) u))) :
    ∀ i j, ¬ Linked (C.fill (redex client (redex (nest k b) u))) i j := by
  intro i j edge
  let W := redex (nest k b) u
  let M := C.fill (redex client W)
  let root := holeOcc (redex client W) C
  let r : Occ M W := .arg root
  have yes : Selected M (vertex (Literal M) (embedSite r .result)) := by
    simpa only [r,embedSite,root,atHole] using needed
  obtain ⟨ss,sc⟩ := Q072CanonicalCut.scopeAt r
  have laws := Q076Contraction.lawsAt (Q062PrincipalGraph.rawBoundedOfPositive pos) r sc
  have fn := laws.2.2.1
  have returns := (Q071Principal.deterministic (Literal M) fn.1 fn.2.1 laws.2.1).2
  have saved := underPrefix k 0 (by simpa using head) fn.2.2 (by rfl) (returns.symm ▸ yes)
  exact Q081InnerQuiet.innerQuiet pos two edge root yes (.fn .here) (Nat.zero_lt_succ _) saved

/-- This covers an identity-wrapped operand I u as well as arbitrary projections
    and further head arguments, without requiring u or b to be closed. -/
theorem original (C : Context) (k : Nat) (head : HeadAt k b)
    (pos : Positive.HasType [] (C.fill (redex client (redex (nest k b) u))) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex client (redex (nest k b) u))))
    (needed : Selected _ (operand C client (redex (nest k b) u))) :
    ∃ t, Proper [] t ∧ SystemF [] [] (C.fill (redex client (redex (nest k b) u))) t :=
  Q071Principal.closedNoLinks (Q062PrincipalGraph.rawBoundedOfPositive pos)
    (noLink C k head pos two needed)

end Problem5.Work.Q082HeadRedex
