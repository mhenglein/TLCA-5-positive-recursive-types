import Problem5.Omega
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q012
open Positive
private theorem upLookup {j : Omega.Kind}
    (keep : ∀ i l, d[i]? = some l → d'[r i]? = some l) :
    ∀ i l, (j :: d)[i]? = some l → (j :: d')[upRen r i]? = some l := by
  intro i l entry
  cases i with
  | zero => exact entry
  | succ n => exact keep n l entry
private theorem renameKind (h : Omega.HasKind d t k)
    (r : Nat → Nat) (keep : ∀ i j, d[i]? = some j → d'[r i]? = some j) :
    Omega.HasKind d' (t.rename r) k := by
  induction h generalizing d' r with
  | var atIndex => exact .var (keep _ _ atIndex)
  | arr _ _ ha hb => exact .arr (ha r keep) (hb r keep)
  | all _ ih => exact .all (ih (upRen r) (upLookup keep))
  | abs _ ih => exact .abs (ih (upRen r) (upLookup keep))
  | app _ _ hf ha => exact .app (hf r keep) (ha r keep)
private theorem upSub {j : Omega.Kind}
    (hs : ∀ i l, d[i]? = some l → Omega.HasKind d' (s i) l) :
    ∀ i l, (j :: d)[i]? = some l → Omega.HasKind (j :: d') (Omega.liftSub s i) l := by
  intro i l entry
  cases i with
  | zero => exact .var entry
  | succ n => exact renameKind (hs n l entry) Nat.succ (fun _ _ e => e)
private theorem substKind (h : Omega.HasKind d t k) (s : Nat → Omega.Ty)
    (hs : ∀ i j, d[i]? = some j → Omega.HasKind d' (s i) j) :
    Omega.HasKind d' (t.subst s) k := by
  induction h generalizing d' s with
  | var atIndex => exact hs _ _ atIndex
  | arr _ _ ha hb => exact .arr (ha s hs) (hb s hs)
  | all _ ih => exact .all (ih _ (upSub hs))
  | abs _ ih => exact .abs (ih _ (upSub hs))
  | app _ _ hf ha => exact .app (hf s hs) (ha s hs)
theorem resultKind (h : Omega.HasType d g m a) : Omega.HasKind d a .star := by
  induction h with
  | var _ k | conv _ _ k _ => exact k
  | lam k _ ih => exact .arr k ih
  | app _ _ ih _ => cases ih with | arr _ k => exact k
  | gen _ ih => exact .all ih
  | inst _ arg ih =>
    cases ih with
    | all b =>
      apply substKind b
      intro i j lookup
      cases i with
      | zero =>
        simp at lookup
        subst j
        exact arg
      | succ n => exact .var lookup
end Problem5.Work.Q012
