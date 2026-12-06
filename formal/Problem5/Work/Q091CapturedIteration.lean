import Problem5.Work.Q081FiniteArguments
import Problem5.Work.Q091CapturedTwoHead
import Problem5.Work.Q010

namespace Problem5.Work.Q091CapturedIteration

open Omega Q043ConsumerSets Q048OpenTails
open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ RawScope embedSite)
open Q071Principal (Literal Selected Linked vertex)
open Q039LinearExpansion (nodes)
open Q075Origin (pending)
open Q076Contraction (follow)
open Q010 (iterTerm)

/-- λp.(λz.y) U, where U is under p, a and y and may use all three. -/
def supplier (U : Term) : Term := .lam (.app (.lam (.var 3)) U)

/-- λy a.(λx.xⁿ⁺¹ a) (λp.(λz.y) U). -/
def subject (n : Nat) (U : Term) : Term :=
  .lam (.lam (.app (.lam (iterTerm (.var 0) (.var 1) (n+1))) (supplier U)))

private abbrev outer : Occ (subject n U) (.app (.lam (iterTerm (.var 0) (.var 1) (n+1))) (supplier U)) :=
  .body (.body .here)

private theorem needed (pos : Positive.HasType [] (subject n U) ty) :
    Selected (subject n U) (vertex (Literal (subject n U)) (embedSite (.arg outer) .result)) := by
  let p := outer (n := n) (U := U)
  let l := Literal (subject n U)
  have bound := Q062PrincipalGraph.rawBoundedOfPositive pos
  obtain ⟨_,sc⟩ := Q072CanonicalCut.scopeAt p
  have here := Q076Contraction.lawsAt bound p sc
  have fn := here.2.2.1
  have body := fn.2.2
  have chosen := body.1
  have same := (Q071Principal.deterministic l fn.1 fn.2.1 here.2.1).1
  rw [← Option.some.inj body.2.2.1,same] at chosen
  exact .call chosen

private abbrev bot := packageTy 0

private theorem bottomEnv {M : Term} (ss : List (Site M)) :
    Q081FiniteArguments.Env M ss d (List.replicate ss.length bot) D bot := by
  intro i s loc
  have hi := (List.getElem?_eq_some_iff.mp loc).choose
  exact ⟨bot,by simp [hi],properPackage 0,fun _ => .inl rfl⟩

/-- The one-way case for a nonlinear client and an arbitrary captured computation
    below the supplier. Only the source typing and literal two-head bound are assumed. -/
theorem original (n : Nat) (U : Term) (pos : Positive.HasType [] (subject n U) ty)
    (two : Q073Reduction.AtMostTwo (subject n U)) :
    ∃ t, Proper [] t ∧ SystemF [] [] (subject n U) t := by
  classical
  let M := subject n U
  have bounded := Q062PrincipalGraph.rawBoundedOfPositive pos
  by_cases has : ∃ i j, Linked M i j
  · obtain ⟨i,j,edge⟩ := has
    let top := outer (n := n) (U := U)
    let root := Occ.arg top
    let atU : Occ (supplier U) U := .arg (.body .here)
    let ss : List (Site M) := [.body (.body (.arg .binder)),.body .binder,.binder]
    have scope : RawScope M (follow root atU) ss := .arg (.body (.arg (.body (.body .root))))
    have budget {m} (p : Occ M m) : pending p ≤ nodes M := by
      have h := Q081InnerQuiet.pendingBudget p
      omega
    have pb : Proper [] bot := properPackage 0
    have quiet {b} (q : Occ (supplier U) (.lam b)) := Q081InnerQuiet.innerQuiet pos two edge top (needed pos) q
    obtain ⟨u,pu,typed,_⟩ := Q081FiniteArguments.synthesizeIn bounded root quiet budget pb atU scope
      (bottomEnv ss) [] rfl (by simp)
    have W : SystemF [] [bot,bot] (supplier U) (.arr bot bot) :=
      .lam pb (.app (.lam pu (.var rfl pb)) typed)
    have client (k : Nat) :
        SystemF [] [.arr bot bot,bot,bot] (iterTerm (.var 0) (.var 1) k) bot := by
      induction k with
      | zero => exact .var rfl pb
      | succ k ih => exact .app (.var rfl (.arr pb pb)) ih
    exact ⟨_,.arr pb (.arr pb pb),.lam pb (.lam pb (.app (.lam (.arr pb pb) (client (n+1))) W))⟩
  · exact Q071Principal.closedNoLinks bounded (fun i j edge => has ⟨i,j,edge⟩)

/-- The concrete linked two-head control is the first member of the larger family. -/
theorem firstControl : subject 0 (.app (.var 0) (.var 2)) = Q091CapturedTwoHead.subject := rfl

end Problem5.Work.Q091CapturedIteration
