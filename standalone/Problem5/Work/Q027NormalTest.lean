import Problem5.Omega
import Problem5.Work.Q001Basis
import Problem5.Work.Q006Confluence
import Problem5.Work.Q012
import Problem5.Work.Q015Reduction
import Problem5.Work.Q023Normalization
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q027NormalTest
open Omega Q001Basis Q006Confluence
/-- Constructor-convertible context entries allow the identical term derivation. -/
private theorem changeContext {g' : List Ty} (h : HasType d g m t)
    (keep : ∀ (i : Nat) b, g[i]? = some b → ∃ c, g'[i]? = some c ∧ HasKind d c .star ∧ Conv c b) :
    HasType d g' m t := by
  induction h generalizing g' with
  | var entry kb =>
    obtain ⟨_, entry', kc, eq⟩ := keep _ _ entry
    exact .conv (.var entry' kc) eq kb
  | lam kb _ ih =>
    apply HasType.lam kb
    apply ih
    intro i b entry
    cases i with
    | zero => exact ⟨_, rfl, kb, (Option.some.inj entry) ▸ Conv.refl⟩
    | succ i => exact keep i _ entry
  | app _ _ f u => exact .app (f keep) (u keep)
  | gen _ ih =>
    apply HasType.gen
    apply ih
    intro i b entry
    simp only [List.getElem?_map, Option.map_eq_some_iff] at entry
    obtain ⟨v, atI, rfl⟩ := entry
    obtain ⟨c, atC, kc, eq⟩ := keep _ _ atI
    exact ⟨_, by simp [atC], kindRen kc (fun _ _ e => e), Q023Normalization.convRename eq _⟩
  | inst _ k ih => exact .inst (ih keep) k
  | conv _ eq k ih => exact .conv (ih keep) eq k
/-- Exact arrow elimination for a syntactic lambda in a well-kinded context. -/
theorem lambdaBody (h : HasType d g (.lam m) (.arr a b)) (wf : Q015Reduction.Good d g) :
    HasType d (a :: g) m b := by
  obtain ⟨v, eq, view⟩ := Q015Reduction.lambdaView h
  cases view with
  | all => exact False.elim (arrNotAll eq)
  | arrow k body =>
    obtain ⟨dom, cod⟩ := arrInjective eq
    cases Q012.resultKind h with
    | arr ka kb =>
      apply HasType.conv _ (.sym cod) kb
      apply changeContext body
      intro i t entry
      cases i with
      | zero => exact ⟨_, rfl, ka, (Option.some.inj entry) ▸ dom⟩
      | succ i => exact ⟨_, entry, wf i t entry, .refl⟩
end Problem5.Work.Q027NormalTest
