import Problem5.Work.Q090IteratedMethod

namespace Problem5.Work.Q090PointwiseTree

open Omega
open Q012 (NumeralTree)
open Q090ShapeReduction (value)
open Q090NumeralTrees

private abbrev unary := Kind.arr .star .star
private abbrev binary := Kind.arr .star (.arr .star .star)

private theorem bidirSub (c h : Ty) (s : Nat → Ty) :
    (bidirTy c h).subst s = bidirTy (c.subst s) (h.subst s) := by
  simp [bidirTy, Ty.subst, Q006Confluence.tySR, Q006Confluence.tyRS, liftSub,
    Q006Confluence.tyRR,Ty.rename]

private theorem familyApply (h : Ty) (r : Nat → Nat) :
    Conv (.app (pFamily.rename r) h) (bidirTy (.var (r 0)) h) := by
  change Conv (.app (.abs unary ((bidirTy (.var 1) (.var 0)).rename (upRen r))) h) _
  rw [bidirTyRename]
  exact (Conv.beta (b := bidirTy (.var ((r 0)+1)) (.var 0))).trans
    (by simp [instantiate,bidirSub,Ty.subst,Conv.refl])

private theorem familyPower (m n : Nat) :
    Conv (instantiate (resultTy unary (pFamily.rename Nat.succ) m) (power .star n))
      (bidirNumeralTy (.var 0) (n ^ m)) := by
  unfold resultTy bidirNumeralTy instantiate
  simp only [Ty.subst, iterTySubst, liftSub, Q006Confluence.tySR,Q006Confluence.tyRR,
    Q023Normalization.substVarRename, Ty.rename, powerRename]
  apply Conv.all
  apply Conv.arr
  · exact familyApply _ Nat.succ
  · apply (familyApply _ Nat.succ).trans
    unfold bidirTy valuePower
    simp only [Ty.rename,iterRename,powerRename,upRen]
    apply Conv.all
    apply Conv.all
    apply Conv.arr
    · apply Conv.app Conv.refl
      exact (Q090IteratedMethod.powerTower .star n m (.var 2) (.var 0)).trans
        (Q090NumeralTrees.valuePowerApply (.var 2) (.var 0) (n^m)).sym
    · apply Conv.app _ Conv.refl
      apply Conv.app Conv.refl
      exact (Q090IteratedMethod.powerTower .star n m (.var 2) (.var 1)).trans
        (Q090NumeralTrees.valuePowerApply (.var 2) (.var 1) (n^m)).sym

/-- The value determines the number of layers transferred from right to left
    for every unreduced application tree and one abstract binary family. -/
theorem treeBidir (t : NumeralTree) :
    HasType [binary] [] t.term (bidirNumeralTy (.var 0) (value t)) := by
  induction t with
  | numeral n =>
    rw [Q090ShapeReduction.leafTerm]
    exact bidirNumeral (.var rfl) n
  | app f a _ ha =>
    have op := (Q090IteratedMethod.unary f pFamilyKind).inst (powerKind .star (value a))
    have ar : HasType [binary] [] f.term
        (.arr (instantiate (methodTy unary (pFamily.rename Nat.succ)) (power .star (value a)))
          (instantiate (resultTy unary (pFamily.rename Nat.succ) (value f)) (power .star (value a)))) := op
    exact .app (ar.conv (.arr (innerBeta _) (familyPower _ _))
      (.arr (bidirNumeralKind (.var rfl) _) (bidirNumeralKind (.var rfl) _))) ha

open Q055PushPeel (D stack)

private def countMethod (n : Nat) : Ty :=
  .all .star (.all .star (.arr
    (.app (.app (.var 2) (.var 1)) (stack n (.var 0)))
    (.app (.app (.var 2) (stack n (.var 1))) (.var 0))))

private theorem countIter (n : Nat) (x : Ty) : Conv (iterTy prepend x n) (stack n x) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Conv.app .refl ih).trans (Conv.beta (k := .star) (b := .arr D (.var 0)))

private theorem oneMethod : Conv (bidirTy (.var 0) prepend) (countMethod 1) := by
  exact .all (.all (.arr (.app .refl .beta) (.app (.app .refl .beta) .refl)))

private theorem repeatedMethod (n : Nat) :
    Conv (bidirTy (.var 0) (valuePowerAt prepend n)) (countMethod n) := by
  have keep : (valuePowerAt prepend n).rename (fun i => i+2) = valuePowerAt prepend n := by
    simp [valuePowerAt,prepend,Ty.rename,iterRename,upRen]
  have point (x : Ty) := (valuePowerApply prepend x n).trans (countIter n x)
  unfold bidirTy countMethod
  rw [keep]
  exact .all (.all (.arr (.app .refl (point _)) (.app (.app .refl (point _)) .refl)))

/-- One fixed declaration transfers exactly the value of the tree, on both
    rails of an arbitrary binary family. Its left and right projections serve
    the original push and peel calls. -/
theorem common (t : NumeralTree) : HasType [] [] t.term (Q089Numeral.common (value t)) := by
  let n := value t
  have typed := (treeBidir t).inst prependKind
  have exactForm : HasType [binary] [] t.term
      (.arr (bidirTy (.var 0) prepend) (bidirTy (.var 0) (valuePowerAt prepend n))) := by
    simpa only [bidirNumeralTy,instantiate,Ty.subst,bidirSub,valuePower,valuePowerAt,
      iterTySubst,liftSub,Ty.rename] using typed
  have kind := Q012.resultKind (Q089Numeral.numeralCommon (d := []) (g := []) n)
  change HasKind [] (.all binary (.arr (countMethod 1) (countMethod n))) .star at kind
  cases kind with
  | all body => exact .gen (exactForm.conv (.arr oneMethod (repeatedMethod n)) body)

def result (n : Nat) : Ty := .arr D (.all .star (.all .star (.arr (.var 1) (stack n (.var 1)))))

/-- The same bound tree is used at push and peel. The displayed result
    records the exact stack height from the push call. -/
theorem observer (t : NumeralTree) : HasType [] [] (Q089Rechoose.use t.term) (result (value t)) :=
  Q089Numeral.useAt (g := []) _ (appendWeak (common t) [D])

theorem deepControl :
    HasType [] [] (Q089Rechoose.use
      (Q012.NumeralTree.app (.app (.numeral 2) (.numeral 3)) (.numeral 2)).term) (result 512) :=
  observer _

/-- Reversing association in the three-leaf control changes 512 to 64.
    The two zero cases retain the raw applications as well. -/
theorem controls :
    HasType [] [] (Q089Rechoose.use
      (Q012.NumeralTree.app (.numeral 2) (.app (.numeral 3) (.numeral 2))).term) (result 64) ∧
    HasType [] [] (Q089Rechoose.use (Q012.NumeralTree.app (.numeral 0) (.numeral 0)).term) (result 1) ∧
    HasType [] [] (Q089Rechoose.use (Q012.NumeralTree.app (.numeral 3) (.numeral 0)).term) (result 0) :=
  ⟨observer _,observer _,observer _⟩

end Problem5.Work.Q090PointwiseTree
