import Problem5.Work.Q089Numeral
import Problem5.Work.Q012

namespace Problem5.Work.Q090NumeralTrees

open Omega
open Q010 (iterTerm numeral)
open Q055PushPeel (D)

/-!  A higher-kinded Church-numeral interface.

The important point for Q090 is that the constructor being iterated need not
have kind `* -> *`.  At kind `k`, `P` is a proper-type-valued family and a
one-step method has type `∀x : k. P x -> P (F x)`.  This is the interface
needed to pass one numeral as the method argument of another numeral.
-/

private def iterTy (f x : Ty) : Nat → Ty
  | 0 => x
  | n+1 => .app f (iterTy f x n)

private def up2 (t : Ty) : Ty := t.rename (fun i => i + 2)

private theorem kindRen (h : HasKind d t j)
    (keep : ∀ i l, d[i]? = some l → d'[r i]? = some l) :
    HasKind d' (t.rename r) j := by
  induction h generalizing d' r with
  | var atI => exact .var (keep _ _ atI)
  | arr _ _ ha hb => exact .arr (ha keep) (hb keep)
  | app _ _ hf hu => exact .app (hf keep) (hu keep)
  | all _ ih | abs _ ih =>
    first | apply HasKind.all | apply HasKind.abs
    apply ih
    intro i l entry
    cases i with
    | zero => exact entry
    | succ i => exact keep i l entry

private def methodTy (k : Kind) (p : Ty) : Ty :=
  .all k
    (.arr (.app (p.rename Nat.succ) (.var 0))
      (.app (p.rename Nat.succ) (.app (.var 1) (.var 0))))

private def resultTy (k : Kind) (p : Ty) (n : Nat) : Ty :=
  .all k
    (.arr (.app (p.rename Nat.succ) (.var 0))
      (.app (p.rename Nat.succ) (iterTy (.var 1) (.var 0) n)))

private def unaryTy (k : Kind) (p : Ty) (n : Nat) : Ty :=
  .all (.arr k k)
    (.arr (methodTy k (p.rename Nat.succ)) (resultTy k (p.rename Nat.succ) n))

private theorem iterKind (hf : HasKind d f (.arr k k)) (hx : HasKind d x k) :
    HasKind d (iterTy f x n) k := by
  induction n with
  | zero => exact hx
  | succ n ih => exact .app hf ih

private theorem methodKind (hp : HasKind (.arr k k :: d) p (.arr k .star)) :
    HasKind (.arr k k :: d) (methodTy k p) .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact .app (kindRen hp (by intro i l h; simp; omega)) (.var rfl)
  · exact .app (kindRen hp (by intro i l h; simp; omega)) (.app (.var rfl) (.var rfl))

private theorem resultKind (hp : HasKind (.arr k k :: d) p (.arr k .star)) (n : Nat) :
    HasKind (.arr k k :: d) (resultTy k p n) .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact .app (kindRen hp (by intro i l h; simp; omega)) (.var rfl)
  · exact .app (kindRen hp (by intro i l h; simp; omega))
      (iterKind (.var rfl) (.var rfl))

private theorem unaryKind (hp : HasKind d p (.arr k .star)) (n : Nat) :
    HasKind d (unaryTy k p n) .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact methodKind (kindRen hp (by intro i l h; simp; omega))
  · exact resultKind (kindRen hp (by intro i l h; simp; omega)) n

private theorem unaryNumeral (hp : HasKind d p (.arr k .star)) (n : Nat) :
    HasType d [] (numeral n) (unaryTy k p n) := by
  apply HasType.gen
  apply HasType.lam
    (methodKind (d := d) (p := p.rename Nat.succ)
      (kindRen hp (by intro i l h; simp; omega)))
  apply HasType.gen
  apply HasType.lam
    (by
      have hp1 : HasKind (.arr k k :: d) (p.rename Nat.succ) (.arr k .star) :=
        kindRen hp (by intro i l h; simp; omega)
      have hp2 : HasKind (k :: .arr k k :: d)
          ((p.rename Nat.succ).rename Nat.succ) (.arr k .star) :=
        kindRen hp1 (by intro i l h; simp; omega)
      exact .app hp2 (.var rfl))
  let ctx :=
    [Ty.app ((p.rename Nat.succ).rename Nat.succ) (.var 0),
      (methodTy k (p.rename Nat.succ)).rename Nat.succ]
  change HasType (k :: (.arr k k) :: d) ctx
    (iterTerm (.var 1) (.var 0) n)
    (Ty.app ((p.rename Nat.succ).rename Nat.succ) (iterTy (.var 1) (.var 0) n))
  induction n with
  | zero => exact .var rfl (by
      apply HasKind.app
      · have hp1 : HasKind (.arr k k :: d) (p.rename Nat.succ) (.arr k .star) :=
          kindRen hp (by intro i l h; simp; omega)
        have hp2 : HasKind (k :: .arr k k :: d)
            ((p.rename Nat.succ).rename Nat.succ) (.arr k .star) :=
          kindRen hp1 (by intro i l h; simp; omega)
        exact hp2
      · exact .var rfl)
  | succ n ih =>
    have point : HasKind (k :: (.arr k k) :: d) (iterTy (.var 1) (.var 0) n) k :=
      iterKind (.var rfl) (.var rfl)
    have step : HasType (k :: (.arr k k) :: d) ctx (.var 1)
        (.arr (Ty.app ((p.rename Nat.succ).rename Nat.succ) (iterTy (.var 1) (.var 0) n))
          (Ty.app ((p.rename Nat.succ).rename Nat.succ) (iterTy (.var 1) (.var 0) (n+1)))) := by
      have inst := HasType.inst
        (HasType.var (i := 1) (d := k :: (.arr k k) :: d) (g := ctx) rfl
          (kindRen
            (methodKind (d := d) (p := p.rename Nat.succ)
              (kindRen hp (by intro i l h; simp; omega)))
            (by intro i l h; simp; omega))) point
      simpa [unaryTy, methodTy, resultTy, up2, iterTy, instantiate, Ty.subst, Ty.rename,
        upRen, liftSub, Q006Confluence.tySR, Q006Confluence.tyIdentity,
        Q006Confluence.tyRR, Q023Normalization.substVarRename, Nat.succ_eq_add_one] using inst
    exact .app step ih

end Problem5.Work.Q090NumeralTrees
