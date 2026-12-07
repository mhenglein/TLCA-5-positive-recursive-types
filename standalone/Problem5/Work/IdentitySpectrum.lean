import Problem5.Work.Q025UniversalDomains
import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q023Normalization
import Problem5.Omega
import Problem5.Work.Q001Basis
import Problem5.Work.Q006Confluence
import Problem5.Work.Q020Spine
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.IdentitySpectrum
open Omega Q006Confluence Q020Spine Q024OrderedInstances
/-- Open a universal typing with a fresh constructor variable, including in open term contexts. -/
theorem freshUniversal (h : HasType d g m (.all k b)) :
    HasType (k :: d) (g.map (Ty.rename Nat.succ)) m b := by
  let shift := fun i => Ty.var (Nat.succ i)
  have e : ∀ t : Ty, t.subst shift = t.rename Nat.succ := by
    intro t
    have eq := tyRS t Ty.var Nat.succ
    rw [tyIdentity] at eq
    exact eq.symm
  have lifted := Q001Basis.typeSub (s := shift) (d' := k :: d) h (by
    intro i l loc
    exact .var (by simpa [shift] using loc))
  have mapEq : g.map (Ty.subst shift) = g.map (Ty.rename Nat.succ) :=
    congrArg (fun f => g.map f) (funext e)
  rw [mapEq,e] at lifted
  have res := HasType.inst lifted (a := .var 0) (HasKind.var (i := 0) rfl)
  have opened : instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
    unfold instantiate
    rw [tySR]
    apply Eq.trans _ (tyIdentity b)
    congr 1
    funext i
    cases i <;> rfl
  simpa only [Ty.rename,opened] using res
end Problem5.Work.IdentitySpectrum
