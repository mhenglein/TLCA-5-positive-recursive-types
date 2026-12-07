import Problem5.Omega
import Problem5.Work.Q001Basis
import Problem5.Work.Q006Confluence
import Problem5.Work.Q012
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q024OrderedInstances
open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q001Basis (kindRen kindSub convSub)
open Problem5.Work.Q012
inductive Elim (d : List Kind) (u : Ty) : Ty → Prop where
  | base : Elim d u u
  | conv : Elim d u a → Conv a b → HasKind d b .star → Elim d u b
  | inst : Elim d u (.all k b) → HasKind d a k →
      Elim d u (instantiate b a)
inductive Ordered : List Kind → Ty → Ty → Prop where
  | elim : Elim d u v → Ordered d u v
  | gen : Ordered (k :: d) (u.rename Nat.succ) b →
      Conv (.all k b) v → HasKind d v .star → Ordered d u v
private theorem shiftSub (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  simp only [tyRS, tySR]
  rfl
private def instSubTy (a : Ty) : Nat → Ty
  | 0 => a
  | i+1 => .var i
private theorem unshift (t a : Ty) :
    (t.rename Nat.succ).subst (instSubTy a) = t := by
  simp [instSubTy, tySR, tyIdentity]
private theorem kindInstantiate (h : HasKind (k :: d) b .star)
    (ha : HasKind d a k) : HasKind d (instantiate b a) .star := by
  apply kindSub h (d' := d) (s := instSubTy a)
  intro i j entry
  cases i with
  | zero =>
    have eq : k = j := by simpa using entry
    cases eq
    exact ha
  | succ i => exact .var (by simpa using entry)
theorem elimSub (h : Elim d u v) (s : Nat → Ty)
    (hs : ∀ i k, d[i]? = some k → HasKind d' (s i) k) :
    Elim d' (u.subst s) (v.subst s) := by
  induction h generalizing d' s with
  | base => exact .base
  | conv h eq hk ih =>
    exact .conv (ih s hs) (convSub eq s) (kindSub hk hs)
  | inst h ha ih =>
    rw [instSub]
    exact .inst (ih s hs) (kindSub ha hs)
theorem orderedSub (h : Ordered d u v) (s : Nat → Ty)
    (hs : ∀ i k, d[i]? = some k → HasKind d' (s i) k) :
    Ordered d' (u.subst s) (v.subst s) := by
  induction h generalizing d' s with
  | elim h => exact .elim (elimSub h s hs)
  | @gen k d u b v h eq hv ih =>
    apply Ordered.gen
    · have inner := ih (d' := k :: d') (s := liftSub s) (hs := by
        intro i j entry
        cases i with
        | zero => exact .var entry
        | succ i => exact kindRen (hs i j entry) (fun _ _ eq => eq))
      rw [shiftSub] at inner
      exact inner
    · exact convSub eq s
    · exact kindSub hv hs
theorem orderedConv (h : Ordered d u a) (eq : Conv a b)
    (hb : HasKind d b .star) : Ordered d u b := by
  cases h with
  | elim h => exact .elim (.conv h eq hb)
  | gen h prev _ => exact .gen h (prev.trans eq) hb
theorem orderedInst (h : Ordered d u (.all k b))
    (ha : HasKind d a k) :
    Ordered d u (instantiate b a) := by
  cases h with
  | elim h => exact .elim (.inst h ha)
  | gen inner eq hv =>
    have binder := allBinderKind eq
    cases binder.1
    have inner' := orderedSub inner
      (instSubTy a)
      (d' := d)
      (hs := by
        intro i j entry
        cases i with
        | zero =>
          cases entry
          exact ha
        | succ i => exact .var (by simpa using entry))
    have cancel : (u.rename Nat.succ).subst (instSubTy a) = u := unshift u a
    rw [cancel] at inner'
    exact orderedConv inner' (convSub binder.2 (instSubTy a)) (kindInstantiate (by
      cases hv with
      | all hb => exact hb) ha)
end Problem5.Work.Q024OrderedInstances
