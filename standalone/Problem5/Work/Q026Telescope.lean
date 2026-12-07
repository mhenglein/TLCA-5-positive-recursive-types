import Problem5.Work.Q024OrderedInstances
import Problem5.Work.IdentitySpectrum
import Problem5.Omega
import Problem5.Work.Q006Confluence
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q026Telescope
open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q024OrderedInstances
/-- A telescope of outer universal binders, with no formation-time shifts. -/
def telescope (ks : List Kind) (t : Ty) : Ty := ks.foldr Ty.all t
/-- Iterate constructor substitution lifting under a telescope of binders. -/
def liftN : Nat → (Nat → Ty) → Nat → Ty
  | 0, s, i => s i
  | _n + 1, _s, 0 => .var 0
  | n + 1, s, i + 1 => (liftN n s i).rename Nat.succ
private theorem liftN_shift (n : Nat) (s : Nat → Ty) :
    liftN n (liftSub s) = liftN (n + 1) s := by
  funext i
  induction n generalizing i with
  | zero =>
      cases i <;> rfl
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => simp only [liftN, ih]
theorem prefixSub (ks : List Kind) (t : Ty) (s : Nat → Ty) :
    (telescope ks t).subst s = telescope ks (t.subst (liftN ks.length s)) := by
  induction ks generalizing t s with
  | nil => rfl
  | cons k ks ih =>
      simp only [telescope, List.foldr, Ty.subst, List.length_cons]
      congr 1
      rw [← liftN_shift]
      change Ty.subst (liftSub s) (telescope ks t) =
        telescope ks (t.subst (liftN ks.length (liftSub s)))
      rw [ih (t := t) (s := liftSub s)]
end Problem5.Work.Q026Telescope
