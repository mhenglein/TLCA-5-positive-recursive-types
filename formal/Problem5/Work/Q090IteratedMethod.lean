import Problem5.Work.Q090NumeralTrees
import Problem5.Work.Q090ShapeReduction

namespace Problem5.Work.Q090IteratedMethod

open Omega
open Q012 (NumeralTree)
open Q090ShapeReduction (value)
open Q090NumeralTrees

/-! Every numeral application tree is an iterator at any constructor kind.
    The operator is used one kind higher in the application case. -/

private theorem iterAtPower (f h : Ty) (s : Nat)
    (step : ∀ x, Conv (.app f x) (iterTy h x s)) (x : Ty) (l : Nat) :
    Conv (iterTy f x l) (iterTy h x (l * s)) := by
  induction l with
  | zero => simp only [Nat.zero_mul, iterTy]; exact Conv.refl
  | succ l ih =>
    have next := Conv.trans (Conv.app (Conv.refl (a := f)) ih)
      (step (iterTy h x (l * s)))
    simpa only [iterTy, iterAdd, Nat.succ_mul] using next

/-- Iterating the operation that raises a constructor to its nth power
    computes n to the mth power when the resulting constructor is applied. -/
theorem powerTower (k : Kind) (n m : Nat) (h x : Ty) :
    Conv (.app (iterTy (power k n) h m) x) (iterTy h x (n ^ m)) := by
  induction m generalizing x with
  | zero => exact Conv.refl
  | succ m ih =>
    have next := Conv.trans (powerApply k n (iterTy (power k n) h m) x)
      (iterAtPower _ h (n ^ m) ih x n)
    simpa only [iterTy, Nat.pow_succ, Nat.mul_comm] using next

local macro "family_norm" : tactic =>
  `(tactic| repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr
                          | apply Conv.abs | apply Conv.app | exact Conv.beta
                          | apply Conv.trans Conv.beta)

private theorem resultFamilyBeta (k : Kind) (p : Ty) (m n : Nat) :
    Conv (instantiate (resultTy (.arr k k) ((methodFamily k p).rename Nat.succ) m)
      (power k n)) (unaryTy k p (n ^ m)) := by
  simp only [methodTy, methodFamily, power, unaryTy, resultTy]
  family_norm
  all_goals simp [iterRename, iterTySubst, Ty.subst, Ty.rename, upRen, liftSub,
    Q006Confluence.tySR, Q006Confluence.tyRR,
    Q023Normalization.substVarRename, Nat.succ_eq_add_one]
  all_goals family_norm
  all_goals
    change Conv (.app (iterTy (power k n) (.var 1) m) (.var 0))
      (iterTy (.var 1) (.var 0) (n ^ m))
    exact powerTower k n m (.var 1) (.var 0)

/-- A tree of Church numerals has a single higher-kinded iterator declaration
    for each kind and proper-type-valued family. The raw term stays intact. -/
theorem unary (t : NumeralTree) {k : Kind} {d : List Kind} {p : Ty}
    (hp : HasKind d p (.arr k .star)) :
    HasType d [] t.term (unaryTy k p (value t)) := by
  induction t generalizing k d p with
  | numeral n => simpa only [Q090ShapeReduction.leafTerm, value] using unaryNumeral hp n
  | app f a ihf iha =>
    have fn := (ihf (methodFamilyKind hp)).inst (powerKind k (value a))
    have ar : HasType d [] f.term
        (.arr (instantiate (methodTy (.arr k k) ((methodFamily k p).rename Nat.succ))
          (power k (value a)))
          (instantiate (resultTy (.arr k k) ((methodFamily k p).rename Nat.succ) (value f))
            (power k (value a)))) := fn
    exact .app (ar.conv (.arr (methodFamilyBeta _) (resultFamilyBeta _ _ _ _))
      (.arr (unaryKind hp _) (unaryKind hp _))) (iha hp)

end Problem5.Work.Q090IteratedMethod
