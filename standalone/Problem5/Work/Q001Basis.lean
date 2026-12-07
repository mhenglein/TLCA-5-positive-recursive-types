import Problem5.Work.Q006Confluence
import Problem5.Work.Q013
import Problem5.Target
import Problem5.Omega
import Problem5.Positive
import Problem5.Syntax
namespace Problem5.Work.Q001Basis
open Positive
open Q013 (Beta renameTerm substTerm)
open Q006Confluence (tyRR tySR tyRS tySS tyIdentity instSub)
def InScope (n : Nat) : Term → Prop
  | .var i => i < n
  | .lam m => InScope (n+1) m
  | .app f u => InScope n f ∧ InScope n u
theorem scopeOfPositive (h : HasType g m a) : InScope g.length m := by
  induction h with
  | var found _ => exact List.getElem?_eq_some_iff.mp found |>.choose
  | lam _ _ ih => exact ih
  | app _ _ hf hu => exact ⟨hf,hu⟩
  | fold _ _ ih | unfold _ ih => exact ih
theorem kindRen (h : Omega.HasKind d t k)
    (keep : ∀ i j, d[i]? = some j → d'[r i]? = some j) :
    Omega.HasKind d' (t.rename r) k := by
  induction h generalizing d' r with
  | var atI => exact .var (keep _ _ atI)
  | arr _ _ ha hb => exact .arr (ha keep) (hb keep)
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | all _ ih | abs _ ih =>
    first | apply Omega.HasKind.all | apply Omega.HasKind.abs
    apply ih
    intro i j entry
    cases i with
    | zero => exact entry
    | succ i => exact keep i j entry
theorem kindSub (h : Omega.HasKind d t k)
    (keep : ∀ i j, d[i]? = some j → Omega.HasKind d' (s i) j) :
    Omega.HasKind d' (t.subst s) k := by
  induction h generalizing d' s with
  | var atI => exact keep _ _ atI
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | arr _ _ hl hr => exact .arr (hl keep) (hr keep)
  | all _ ih | abs _ ih =>
    first | apply Omega.HasKind.all | apply Omega.HasKind.abs
    apply ih
    intro i j entry
    cases i with
    | zero => exact .var entry
    | succ i => exact kindRen (keep i j entry) (fun _ _ eq => eq)
theorem convSub (h : Omega.Conv a b) (s : Nat → Omega.Ty) :
    Omega.Conv (a.subst s) (b.subst s) := by
  induction h generalizing s with
  | refl => exact .refl
  | sym _ ih => exact .sym (ih _)
  | trans _ _ hl hr => exact .trans (hl _) (hr _)
  | beta => rw [instSub]; exact .beta
  | arr _ _ hl hr => exact .arr (hl _) (hr _)
  | app _ _ hl hr => exact .app (hl _) (hr _)
  | all _ ih => exact .all (ih _)
  | abs _ ih => exact .abs (ih _)
theorem typeSub (h : Omega.HasType d g m a)
    (keep : ∀ i j, d[i]? = some j → Omega.HasKind d' (s i) j) :
    Omega.HasType d' (g.map (Omega.Ty.subst s)) m (a.subst s) := by
  induction h generalizing d' s with
  | var v k => exact .var (by simp [v]) (kindSub k keep)
  | lam k _ ih => exact .lam (kindSub k keep) (ih keep)
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | inst ht ka ih => rw [instSub]; exact .inst (ih keep) (kindSub ka keep)
  | conv _ eq k ih => exact .conv (ih keep) (convSub eq _) (kindSub k keep)
  | @gen k d m b g ht ih =>
    apply Omega.HasType.gen
    have mapped : (g.map (Omega.Ty.rename Nat.succ)).map (Omega.Ty.subst (Omega.liftSub s)) =
        (g.map (Omega.Ty.subst s)).map (Omega.Ty.rename Nat.succ) := by
      simp only [List.map_map]
      congr 1
      funext t
      simp [tySR, tyRS, Omega.liftSub]
    rw [← mapped]
    apply ih
    intro i j hk
    cases i with
    | zero => exact .var hk
    | succ i => exact kindRen (keep i j hk) (fun _ _ eq => eq)
end Problem5.Work.Q001Basis
