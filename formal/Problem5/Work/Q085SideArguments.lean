import Problem5.Work.Q081FiniteArguments

namespace Problem5.Work.Q085SideArguments

open Omega Q043ConsumerSets Q048OpenTails
open Q062PrincipalGraph (Occ RawBounded RawScope embedSite)
open Q071Principal (Selected Literal Linked vertex)
open Q039LinearExpansion (nodes)
open Q075Origin (pending)

/-- Open side arguments may refer to any binder on the unreduced operand's
    path. The caller supplies the actual shared target declarations for those binders. -/
theorem side {e : List Ty} (pos : Positive.HasType [] M ty) (two : Q073Reduction.AtMostTwo M)
    (link : Linked M i j) (root : Occ M (.app (.lam client) W))
    (need : Selected M (vertex (Literal M) (embedSite (.arg root) .result)))
    (closed : RawBounded 0 W) (p : Occ W (.app f u)) (scope : RawScope W p ss)
    (pr : Proper d r) (budget : nodes W ≤ D)
    (env : ∀ (k : Nat) v, (ss.map (fun s => vertex (Literal M) (embedSite (.arg root) s)))[k]? = some v →
      ∃ t, e[k]? = some t ∧ Proper d t ∧ (Selected M v → t = packageTy 0 ∨ t = prefixTy D r)) :
    ∃ t, Proper d t ∧ SystemF d e u t := by
  have assign : Q081FiniteArguments.Env W ss d e D r := by
    intro k s loc
    let outer := vertex (Literal M) (embedSite (.arg root) s)
    obtain ⟨t,atI,pt,chosen⟩ := env k outer (by simp [outer,loc])
    refine ⟨t,atI,pt,fun h => chosen ?_⟩
    exact Q081InnerQuiet.selectedAt (Q062PrincipalGraph.rawBoundedOfPositive pos) (.arg root) s h
  have enough {v} (occ : Occ W v) : pending occ ≤ D := by
    have le := Q081InnerQuiet.pendingBudget occ
    omega
  obtain ⟨t,pt,h,_⟩ := Q081FiniteArguments.synthesize closed
    (Q081InnerQuiet.quietInside pos two link root need .here) enough pr (.arg p) (.arg scope) assign [] rfl (by simp)
  exact ⟨t,pt,h⟩

end Problem5.Work.Q085SideArguments
