import Problem5.Work.Q089Numeral
import Problem5.Work.Q012

namespace Problem5.Work.Q090NumeralTrees

open Omega
open Q010 (iterTerm numeral)
open Q055PushPeel (D stack)

/-!  A higher-kinded Church-numeral interface.

The important point for Q090 is that the constructor being iterated need not
have kind `* -> *`.  At kind `k`, `P` is a proper-type-valued family and a
one-step method has type `∀x : k. P x -> P (F x)`.  This is the interface
needed to pass one numeral as the method argument of another numeral.
-/

private def iterTy (f x : Ty) : Nat → Ty
  | 0 => x
  | n+1 => .app f (iterTy f x n)

private theorem iterRename (f x : Ty) (n : Nat) (r : Nat → Nat) :
    (iterTy f x n).rename r = iterTy (f.rename r) (x.rename r) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterTy, Ty.rename, ih]

private theorem iterTySubst (f x : Ty) (s : Nat → Ty) (n : Nat) :
    (iterTy f x n).subst s = iterTy (f.subst s) (x.subst s) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterTy, Ty.subst, ih]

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

/-!  A constructor family whose values are one-step methods.  This is the
outer interface from the research note: the inner numeral is a method for the
outer numeral at constructor kind `k -> k`.
-/

private def methodFamily (k : Kind) (p : Ty) : Ty :=
  .abs (.arr k k) (methodTy k (p.rename Nat.succ))

private def power (k : Kind) (n : Nat) : Ty :=
  .abs (.arr k k) (.abs k (iterTy (.var 1) (.var 0) n))

private theorem methodFamilyKind (hp : HasKind d p (.arr k .star)) :
    HasKind d (methodFamily k p) (.arr (.arr k k) .star) := by
  apply HasKind.abs
  exact methodKind (kindRen hp (by intro i l h; simp; omega))

private theorem powerKind (k : Kind) (n : Nat) :
    HasKind d (power k n) (.arr (.arr k k) (.arr k k)) := by
  apply HasKind.abs
  apply HasKind.abs
  exact iterKind (.var rfl) (.var rfl)

local macro "conv_norm" : tactic =>
  `(tactic| repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr
                          | apply Conv.abs | apply Conv.app | exact Conv.beta
                          | apply Conv.trans Conv.beta)

private theorem iterInstantiate (h : Ty) (n : Nat) :
    (iterTy (.var 1) (.var 0) n).subst
        (liftSub (fun | 0 => h | i + 1 => .var i)) =
      iterTy (h.rename Nat.succ) (.var 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterTy, Ty.subst, liftSub, ih]

private theorem iterInstantiateArg (h x : Ty) (n : Nat) :
    (iterTy (h.rename Nat.succ) (.var 0) n).subst
        (fun | 0 => x | i + 1 => .var i) =
      iterTy h x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [iterTy, Ty.subst, ih, Q006Confluence.tySR, Q006Confluence.tyIdentity]

private theorem powerApply (k : Kind) (n : Nat) (h x : Ty) :
    Conv (.app (.app (power k n) h) x) (iterTy h x n) := by
  have betaOuter := Conv.beta (k := .arr k k)
    (b := .abs k (iterTy (.var 1) (.var 0) n)) (a := h)
  have outerReduced :
      Conv (instantiate (.abs k (iterTy (.var 1) (.var 0) n)) h)
        (.abs k (iterTy (h.rename Nat.succ) (.var 0) n)) := by
    unfold instantiate
    simp only [Ty.subst]
    apply Conv.abs
    change Conv
      ((iterTy (.var 1) (.var 0) n).subst
        (liftSub (fun | 0 => h | i + 1 => .var i)))
      (iterTy (h.rename Nat.succ) (.var 0) n)
    rw [iterInstantiate h n]
    exact Conv.refl
  have inner :=
    (Conv.beta (k := k) (b := iterTy (h.rename Nat.succ) (.var 0) n) (a := x))
  have both := Conv.trans (Conv.app betaOuter (Conv.refl (a := x)))
    (Conv.trans (Conv.app outerReduced (Conv.refl (a := x))) inner)
  unfold instantiate at both
  change Conv _
    ((iterTy (h.rename Nat.succ) (.var 0) n).subst
      (fun | 0 => x | i + 1 => .var i)) at both
  rw [iterInstantiateArg h x n] at both
  simpa [power, instantiate, Ty.subst, Ty.rename, upRen, liftSub,
    Q006Confluence.tySR, Q006Confluence.tyRR, Q023Normalization.substVarRename,
    Nat.succ_eq_add_one] using both

private theorem iterAdd (f x : Ty) (m n : Nat) :
    iterTy f (iterTy f x m) n = iterTy f x (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterTy, ih]

private theorem iterPower (k : Kind) (r n : Nat) (h x : Ty) :
    Conv (iterTy (.app (power k r) h) x n)
      (iterTy h x (n * r)) := by
  induction n with
  | zero => simp [iterTy, Conv.refl]
  | succ n ih =>
    have step := Conv.trans
      (Conv.app (Conv.refl (a := .app (power k r) h)) ih)
      (powerApply k r h (iterTy h x (n * r)))
    simpa [iterTy, iterAdd, Nat.succ_mul] using step

private theorem powerRename (k : Kind) (n : Nat) (r : Nat → Nat) :
    (power k n).rename r = power k n := by
  simp [power, Ty.rename, upRen, iterRename]

private theorem powerCompose (k : Kind) (r n : Nat) (h : Ty) :
    Conv (Ty.app (power k n) (Ty.app (power k r) h))
      (Ty.app (power k (n * r)) h) := by
  have outerBeta := Conv.beta (k := .arr k k)
    (b := .abs k (iterTy (.var 1) (.var 0) n))
    (a := Ty.app (power k r) h)
  have outerReduced :
      Conv (instantiate (.abs k (iterTy (.var 1) (.var 0) n))
        (Ty.app (power k r) h))
        (.abs k (iterTy ((Ty.app (power k r) h).rename Nat.succ) (.var 0) n)) := by
    unfold instantiate
    simp only [Ty.subst]
    apply Conv.abs
    change Conv
      ((iterTy (.var 1) (.var 0) n).subst
        (liftSub (fun | 0 => Ty.app (power k r) h | i + 1 => .var i)))
      (iterTy ((Ty.app (power k r) h).rename Nat.succ) (.var 0) n)
    rw [iterInstantiate (.app (power k r) h) n]
    exact Conv.refl
  have bodyConv :
      Conv (iterTy ((Ty.app (power k r) h).rename Nat.succ) (.var 0) n)
        (iterTy (h.rename Nat.succ) (.var 0) (n * r)) := by
    simpa [Ty.rename, powerRename] using
      (iterPower k r n (h.rename Nat.succ) (.var 0))
  have sourceReduced :=
    Conv.trans outerBeta (Conv.trans outerReduced (Conv.abs bodyConv))
  have targetReduced :
      Conv (Ty.app (power k (n * r)) h)
        (.abs k (iterTy (h.rename Nat.succ) (.var 0) (n * r))) := by
    have beta : Conv (Ty.app (power k (n * r)) h)
        (instantiate (.abs k (iterTy (.var 1) (.var 0) (n * r))) h) := by
      simpa [power] using (Conv.beta (k := .arr k k)
      (b := .abs k (iterTy (.var 1) (.var 0) (n * r))) (a := h)
        : Conv (Ty.app (Ty.abs (.arr k k) (.abs k (iterTy (.var 1) (.var 0) (n * r)))) h)
          (instantiate (.abs k (iterTy (.var 1) (.var 0) (n * r))) h))
    have red : Conv
        (instantiate (.abs k (iterTy (.var 1) (.var 0) (n * r))) h)
        (.abs k (iterTy (h.rename Nat.succ) (.var 0) (n * r))) := by
      unfold instantiate
      simp only [Ty.subst]
      apply Conv.abs
      change Conv
        ((iterTy (.var 1) (.var 0) (n * r)).subst
          (liftSub (fun | 0 => h | i + 1 => .var i)))
        (iterTy (h.rename Nat.succ) (.var 0) (n * r))
      rw [iterInstantiate h (n * r)]
      exact Conv.refl
    exact Conv.trans beta red
  exact Conv.trans sourceReduced targetReduced.sym

private theorem methodFamilyBeta (n : Nat) :
    Conv
      (instantiate (methodTy (.arr k k) ((methodFamily k p).rename Nat.succ)) (power k n))
      (unaryTy k p n) := by
  simp only [methodTy, methodFamily, power, unaryTy, resultTy]
  conv_norm
  all_goals simp [iterRename, Ty.subst, Ty.rename, upRen, liftSub,
    Q006Confluence.tySR, Q006Confluence.tyRR,
    Q023Normalization.substVarRename, Nat.succ_eq_add_one]
  all_goals conv_norm
  all_goals
    change Conv (.app (.app (power k n) (.var 1)) (.var 0))
      (iterTy (.var 1) (.var 0) n)
    exact powerApply k n (.var 1) (.var 0)

/-!  The Q089 two-rail method, rebuilt locally so the Q090 composition proof
does not depend on Q089's private helper declarations. -/

private abbrev binary := Kind.arr .star (.arr .star .star)
private abbrev unary := Kind.arr .star .star

private def bidirTy (c h : Ty) : Ty :=
  .all .star (.all .star
    (.arr
      (.app (.app (c.rename (fun i => i + 2)) (.var 1))
        (.app (h.rename (fun i => i + 2)) (.var 0)))
      (.app (.app (c.rename (fun i => i + 2))
          (.app (h.rename (fun i => i + 2)) (.var 1))) (.var 0))))

private theorem bidirTyRename (c h : Ty) (r : Nat → Nat) :
    (bidirTy c h).rename r = bidirTy (c.rename r) (h.rename r) := by
  simp [bidirTy, Ty.rename, upRen, Q006Confluence.tyRR, Nat.add_assoc]

private def methodLocal (n : Nat) : Ty :=
  .all .star (.all .star
    (.arr
      (.app (.app (.var 2) (.var 1)) (stack n (.var 0)))
      (.app (.app (.var 2) (stack n (.var 1))) (.var 0))))

private def commonLocal (n : Nat) : Ty :=
  .all binary (.arr (methodLocal 1) (methodLocal n))

private def pFamily : Ty := .abs unary (bidirTy (.var 1) (.var 0))

local macro "kind_check" : tactic =>
  `(tactic| repeat' first | exact HasKind.var rfl | apply HasKind.all | apply HasKind.arr
                          | apply HasKind.abs | apply HasKind.app)

private theorem bidirKind (hc : HasKind d c binary) (hh : HasKind d h unary) :
    HasKind d (bidirTy c h) .star := by
  apply HasKind.all
  apply HasKind.all
  apply HasKind.arr
  · exact .app (.app (kindRen hc (by intro i l e; simp; omega)) (.var rfl))
      (.app (kindRen hh (by intro i l e; simp; omega)) (.var rfl))
  · exact .app (.app (kindRen hc (by intro i l e; simp; omega))
      (.app (kindRen hh (by intro i l e; simp; omega)) (.var rfl))) (.var rfl)

private theorem pFamilyKind :
    HasKind [binary] pFamily (.arr unary .star) := by
  apply HasKind.abs
  apply bidirKind
  · exact .var rfl
  · exact .var rfl

private theorem stackKind (n : Nat) (hx : HasKind d x .star) :
    HasKind d (stack n x) .star := by
  induction n with
  | zero => exact hx
  | succ n ih => exact .arr (by kind_check) ih

private theorem commonLocalKind (n : Nat) : HasKind [] (commonLocal n) .star := by
  apply HasKind.all
  apply HasKind.arr
  · kind_check
    all_goals exact stackKind n (.var rfl)
  · kind_check
    all_goals exact stackKind n (.var rfl)

private theorem pairIntermediate (m n : Nat) :
    HasType [binary] [] (.app (numeral m) (numeral n))
      (instantiate (resultTy (.arr unary unary)
          ((methodFamily unary pFamily).rename Nat.succ) m)
        (power unary n)) := by
  have inner : HasType [binary] [] (numeral n) (unaryTy unary pFamily n) :=
    unaryNumeral pFamilyKind n
  have outer : HasType [binary] [] (numeral m)
      (unaryTy (.arr unary unary) (methodFamily unary pFamily) m) :=
    unaryNumeral (methodFamilyKind (p := pFamily) pFamilyKind) m
  have outerInst := outer.inst (powerKind unary n)
  have outerArrow : HasType [binary] [] (numeral m)
      (.arr
        (instantiate (methodTy (.arr unary unary)
            ((methodFamily unary pFamily).rename Nat.succ)) (power unary n))
        (instantiate (resultTy (.arr unary unary)
            ((methodFamily unary pFamily).rename Nat.succ) m) (power unary n))) := by
    simpa [unaryTy, instantiate, Ty.subst, Ty.rename, upRen, liftSub,
      Q006Confluence.tySR, Q006Confluence.tyRR, Q023Normalization.substVarRename,
      Nat.succ_eq_add_one] using outerInst
  have resultBase : HasKind
      (.arr (.arr unary unary) (.arr unary unary) :: [binary])
      (resultTy (.arr unary unary) ((methodFamily unary pFamily).rename Nat.succ) m) .star :=
    resultKind (d := [binary]) (k := .arr unary unary)
      (p := (methodFamily unary pFamily).rename Nat.succ)
      (kindRen (methodFamilyKind (p := pFamily) pFamilyKind)
        (by
          intro i l h
          cases i with
          | zero => exact h
          | succ i => exact h)) m
  have resultInst : HasKind [binary]
      (instantiate (resultTy (.arr unary unary)
        ((methodFamily unary pFamily).rename Nat.succ) m) (power unary n)) .star := by
    have sub := Q001Basis.kindSub resultBase
      (d' := [binary])
      (s := fun | 0 => power unary n | i + 1 => .var i)
      (by
        intro i l h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero] at h
          cases h
          exact powerKind (d := [binary]) unary n
        | succ i =>
          simp only [List.getElem?_cons_succ] at h
          exact .var h)
    change HasKind [binary]
      (Ty.subst (fun | 0 => power unary n | i + 1 => .var i)
        (resultTy (.arr unary unary)
          ((methodFamily unary pFamily).rename Nat.succ) m)) .star
    exact sub
  have domConv : Conv
      (instantiate (methodTy (.arr unary unary)
          ((methodFamily unary pFamily).rename Nat.succ)) (power unary n))
      (unaryTy unary pFamily n) := methodFamilyBeta n
  have dom := HasType.conv outerArrow
    (Conv.arr domConv Conv.refl)
    (.arr (unaryKind pFamilyKind n) resultInst)
  exact .app dom inner

private def valuePower (n : Nat) : Ty :=
  .abs .star (iterTy (.var 1) (.var 0) n)

private def valuePowerAt (f : Ty) (n : Nat) : Ty :=
  .abs .star (iterTy (f.rename Nat.succ) (.var 0) n)

private theorem iterSubst (f x : Ty) (n : Nat) :
    (iterTy (f.rename Nat.succ) (.var 0) n).subst
        (fun | 0 => x | i + 1 => .var i) = iterTy f x n := by
  have fsub : (f.rename Nat.succ).subst
      (fun | 0 => x | i + 1 => .var i) = f := by
    rw [Q006Confluence.tySR, Q006Confluence.tyIdentity]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterTy, Ty.subst]
    rw [fsub, ih]

private theorem valuePowerApply (f x : Ty) (n : Nat) :
    Conv (Ty.app (valuePowerAt f n) x) (iterTy f x n) := by
  have beta := Conv.beta (k := .star)
    (b := iterTy (f.rename Nat.succ) (.var 0) n) (a := x)
  have rhs : instantiate (iterTy (f.rename Nat.succ) (.var 0) n) x =
      iterTy f x n := by
    unfold instantiate
    exact iterSubst f x n
  rw [rhs] at beta
  simpa [valuePowerAt] using beta

private def bidirNumeralTy (c : Ty) (n : Nat) : Ty :=
  .all unary
    (.arr (bidirTy (c.rename Nat.succ) (.var 0))
      (bidirTy (c.rename Nat.succ) (valuePower n)))

private theorem valuePowerKind (n : Nat) :
    HasKind (unary :: d) (valuePower n) unary := by
  apply HasKind.abs
  exact iterKind (.var rfl) (.var rfl)

private theorem bidirNumeralKind (hc : HasKind d c binary) (n : Nat) :
    HasKind d (bidirNumeralTy c n) .star := by
  apply HasKind.all
  apply HasKind.arr
  · apply bidirKind
    · exact kindRen hc (by intro i l h; simp; omega)
    · exact .var rfl
  · apply bidirKind
    · exact kindRen hc (by intro i l h; simp; omega)
    · exact valuePowerKind n

private theorem iterRight (f y : Ty) (n : Nat) :
    iterTy f (Ty.app f y) n = Ty.app f (iterTy f y n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterTy, ih]

private theorem bidirRepeat
    (hf : HasKind d f unary)
    (op : HasType d g s (bidirTy c f))
    (kx : HasKind d x .star) (ky : HasKind d y .star)
    (zok : HasType d g z
      (Ty.app (Ty.app c x) (iterTy f y n))) :
    HasType d g (iterTerm s z n)
      (Ty.app (Ty.app c (iterTy f x n)) y) := by
  induction n generalizing y with
  | zero => exact zok
  | succ n ih =>
    have fx : HasKind d (Ty.app f (iterTy f x n)) .star :=
      .app hf (iterKind (n := n) hf kx)
    have fy : HasKind d (Ty.app f y) .star := .app hf ky
    have zrec : HasType d g z
        (Ty.app (Ty.app c x) (iterTy f (Ty.app f y) n)) := by
      simpa [iterTy, iterRight] using zok
    have prev := ih (y := Ty.app f y) (ky := fy) zrec
    have op1 := op.inst (iterKind (n := n) hf kx)
    have op2 := op1.inst ky
    have step : HasType d g s
        (Ty.arr (Ty.app (Ty.app c (iterTy f x n)) (Ty.app f y))
          (Ty.app (Ty.app c (Ty.app f (iterTy f x n))) y)) := by
      simpa [bidirTy, instantiate, Ty.subst, iterTy, Ty.rename, upRen, liftSub,
        Q006Confluence.tySR, Q006Confluence.tyRR, Q006Confluence.tyIdentity,
        Q023Normalization.substVarRename] using op2
    exact .app step prev

private theorem bidirNumeral (hc : HasKind d c binary) (n : Nat) :
    HasType d [] (numeral n) (bidirNumeralTy c n) := by
  apply HasType.gen
  apply HasType.lam
    (bidirKind
      (kindRen hc (by intro i l h; simp; omega))
      (.var rfl))
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam (by
    have hc1 : HasKind (unary :: d) (c.rename Nat.succ) binary :=
      kindRen hc (by
        intro i l h
        cases i with
        | zero => exact h
        | succ i => exact by simpa using h)
    have cc : HasKind (Kind.star :: Kind.star :: unary :: d)
        (Ty.rename (fun i => i + 2) (c.rename Nat.succ)) binary :=
      kindRen hc1 (by intro i l h; exact by simpa using h)
    have ff : HasKind (Kind.star :: Kind.star :: unary :: d)
        (Ty.rename (fun i => i + 2) (valuePower n)) unary :=
      kindRen (valuePowerKind (d := d) n) (by intro i l h; exact by simpa using h)
    exact .app (.app cc (.var rfl)) (.app ff (.var rfl)))
  let cc := Ty.rename (fun i => i + 2) (c.rename Nat.succ)
  let ff := Ty.rename (fun i => i + 2) (valuePower n)
  let ctx := [Ty.app (Ty.app cc (.var 1)) (Ty.app ff (.var 0)),
    (bidirTy (c.rename Nat.succ) (.var 0)).rename Nat.succ |>.rename Nat.succ]
  change HasType (Kind.star :: Kind.star :: unary :: d) ctx
    (iterTerm (.var 1) (.var 0) n)
    (Ty.app (Ty.app cc (Ty.app ff (.var 1))) (.var 0))
  have cck : HasKind (Kind.star :: Kind.star :: unary :: d) cc binary := by
    have hc1 : HasKind (unary :: d) (c.rename Nat.succ) binary :=
      kindRen hc (by
        intro i l h
        cases i with
        | zero => exact h
        | succ i => exact by simpa using h)
    exact kindRen hc1 (by intro i l h; exact by simpa using h)
  have ffk : HasKind (Kind.star :: Kind.star :: unary :: d) ff unary := by
    exact kindRen (valuePowerKind (d := d) n)
      (by intro i l h; simpa [ff] using h)
  have fk : HasKind (Kind.star :: Kind.star :: unary :: d) (.var 2) unary := .var rfl
  have xk : HasKind (Kind.star :: Kind.star :: unary :: d) (.var 1) .star := .var rfl
  have yk : HasKind (Kind.star :: Kind.star :: unary :: d) (.var 0) .star := .var rfl
  have opTyEq :
      ((bidirTy (c.rename Nat.succ) (.var 0)).rename Nat.succ).rename Nat.succ =
        bidirTy cc (.var 2) := by
    calc
      ((bidirTy (c.rename Nat.succ) (.var 0)).rename Nat.succ).rename Nat.succ =
          bidirTy (((c.rename Nat.succ).rename Nat.succ).rename Nat.succ)
            (((Ty.var 0).rename Nat.succ).rename Nat.succ) := by
              exact (congrArg (fun t : Ty => t.rename Nat.succ)
                (bidirTyRename (c.rename Nat.succ) (Ty.var 0) Nat.succ)).trans
                (bidirTyRename ((c.rename Nat.succ).rename Nat.succ)
                  ((Ty.var 0).rename Nat.succ) Nat.succ)
      _ = bidirTy cc (.var 2) := by
        simp [cc, Ty.rename, Q006Confluence.tyRR, Nat.add_assoc]
  have op : HasType (Kind.star :: Kind.star :: unary :: d) ctx (.var 1)
      (bidirTy cc (.var 2)) := by
    have storedK : HasKind (Kind.star :: Kind.star :: unary :: d)
        (((bidirTy (c.rename Nat.succ) (.var 0)).rename Nat.succ).rename Nat.succ)
        .star := by
      rw [opTyEq]
      exact bidirKind cck fk
    have opRaw : HasType (Kind.star :: Kind.star :: unary :: d) ctx (.var 1)
        (((bidirTy (c.rename Nat.succ) (.var 0)).rename Nat.succ).rename Nat.succ) := by
      exact .var rfl storedK
    rw [opTyEq] at opRaw
    exact opRaw
  have z0 : HasType (Kind.star :: Kind.star :: unary :: d) ctx (.var 0)
      (Ty.app (Ty.app cc (.var 1)) (Ty.app ff (.var 0))) := by
    apply HasType.var
    · rfl
    · exact .app (.app cck xk) (.app ffk yk)
  have ffEq : ff = valuePowerAt (.var 2) n := by
    simp [ff, valuePower, valuePowerAt, Ty.rename, upRen, iterRename]
  have zConv : Conv
      (Ty.app (Ty.app cc (.var 1)) (Ty.app ff (.var 0)))
      (Ty.app (Ty.app cc (.var 1)) (iterTy (.var 2) (.var 0) n)) := by
    rw [ffEq]
    exact Conv.app Conv.refl (valuePowerApply (.var 2) (.var 0) n)
  have z1 := HasType.conv z0 zConv
    (.app (.app cck xk) (iterKind fk yk))
  have repeated := bidirRepeat
    (d := Kind.star :: Kind.star :: unary :: d)
    (c := cc) (f := .var 2) (g := ctx) (s := .var 1)
    (x := .var 1) (y := .var 0) (z := .var 0) (n := n)
    fk op xk yk z1
  have outConv : Conv
      (Ty.app (Ty.app cc (iterTy (.var 2) (.var 1) n)) (.var 0))
      (Ty.app (Ty.app cc (Ty.app ff (.var 1))) (.var 0)) := by
    rw [ffEq]
    apply Conv.app
    · apply Conv.app Conv.refl
      exact (valuePowerApply (.var 2) (.var 1) n).sym
    · exact Conv.refl
  exact HasType.conv repeated outConv
    (.app (.app cck (.app ffk xk)) yk)

/-!  Pairing two numerals uses the same indexed family at kind `* -> *`.

The inner numeral is the one-step map for the outer numeral: both quantify
over the constructor `F`, and the outer result is then specialized to the
fixed prepend constructor used by the K/peel client. -/

private def prepend : Ty := .abs .star (.arr D (.var 0))

private theorem prependKind : HasKind [binary] prepend unary := by
  apply HasKind.abs
  exact .arr (by kind_check) (.var rfl)

private def pairResultTy (m n : Nat) : Ty :=
  instantiate (resultTy unary (pFamily.rename Nat.succ) m) (power .star n)

private def pairBodyTy (m n : Nat) : Ty :=
  Ty.subst (liftSub (fun | 0 => power .star n | i + 1 => .var i))
    (.arr
      (.app ((pFamily.rename Nat.succ).rename Nat.succ) (.var 0))
      (.app ((pFamily.rename Nat.succ).rename Nat.succ)
        (iterTy (.var 1) (.var 0) m)))

private def pairSub (n : Nat) : Nat → Ty
  | 0 => power .star n
  | i + 1 => .var i

private def pairAt : Nat → Ty
  | 0 => prepend
  | i + 1 => .var i

def pairInputTy (_m n : Nat) : Ty :=
  Ty.subst pairAt
    (Ty.subst (liftSub (pairSub n))
      (.app ((pFamily.rename Nat.succ).rename Nat.succ) (.var 0)))

def pairOutputTy (m n : Nat) : Ty :=
  Ty.subst pairAt
    (Ty.subst (liftSub (pairSub n))
      (.app ((pFamily.rename Nat.succ).rename Nat.succ)
        (iterTy (.var 1) (.var 0) m)))

def pairCommonTy (m n : Nat) : Ty :=
  .all binary (.arr (pairInputTy m n) (pairOutputTy m n))

private theorem innerBeta (n : Nat) :
    Conv
      (instantiate (methodTy unary (pFamily.rename Nat.succ)) (power .star n))
      (bidirNumeralTy (.var 0) n) := by
  simp only [methodTy, pFamily, bidirNumeralTy, power, instantiate, Ty.subst]
  conv_norm
  all_goals
    rw [Q006Confluence.tySR]
    rw [Q006Confluence.tyRR, Q006Confluence.tyRR]
    rw [iterRename]
    rw [iterTySubst]
    simp [Ty.subst, Ty.rename, upRen, liftSub, Nat.add_assoc]
    rw [iterRename]
    simp only [Ty.rename, upRen]
    simp only [Nat.zero_add]
    have h : (2 + 1 : Nat) = 3 := by omega
    rw [h]
    exact Conv.refl

private theorem innerDomainKind (n : Nat) :
    HasKind [binary]
      (instantiate (methodTy unary (pFamily.rename Nat.succ)) (power .star n)) .star := by
  have hp : HasKind (Kind.arr unary unary :: [binary])
      (pFamily.rename Nat.succ) (Kind.arr unary .star) :=
    kindRen pFamilyKind (by intro i l h; simp; omega)
  have base : HasKind (Kind.arr unary unary :: [binary])
      (methodTy unary (pFamily.rename Nat.succ)) .star := methodKind hp
  have sub := Q001Basis.kindSub base (d' := [binary])
      (s := fun | 0 => power .star n | i + 1 => .var i) (by
        intro i l h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero] at h
          cases h
          exact powerKind (d := [binary]) .star n
        | succ i =>
          simp only [List.getElem?_cons_succ] at h
          exact .var h)
  change HasKind [binary]
    (Ty.subst (fun | 0 => power .star n | i + 1 => .var i)
      (methodTy unary (pFamily.rename Nat.succ))) .star
  exact sub

theorem pairCommon (m n : Nat) :
    HasType [] [] (.app (numeral m) (numeral n)) (pairCommonTy m n) := by
  have inner : HasType [binary] [] (numeral n) (unaryTy unary pFamily n) :=
    unaryNumeral pFamilyKind n
  have outer : HasType [binary] [] (numeral m) (unaryTy unary pFamily m) :=
    unaryNumeral pFamilyKind m
  have outerInst := outer.inst (powerKind (d := [binary]) .star n)
  have outerArrow : HasType [binary] [] (numeral m)
      (.arr (instantiate (methodTy unary (pFamily.rename Nat.succ)) (power .star n))
        (pairResultTy m n)) := by
    simpa [unaryTy, resultTy, pairResultTy, instantiate, Ty.subst, Ty.rename,
      upRen, liftSub, Q006Confluence.tySR, Q006Confluence.tyRR,
      Q006Confluence.tyIdentity, Q023Normalization.substVarRename,
      Nat.succ_eq_add_one] using outerInst
  have innerAt : HasType [binary] [] (numeral n)
      (instantiate (methodTy unary (pFamily.rename Nat.succ)) (power .star n)) := by
    exact HasType.conv (bidirNumeral (d := [binary]) (c := .var 0) (.var rfl) n)
      (innerBeta n).sym (innerDomainKind n)
  have paired : HasType [binary] [] (.app (numeral m) (numeral n))
      (pairResultTy m n) := .app outerArrow innerAt
  have specialized := paired.inst prependKind
  apply HasType.gen
  exact specialized

private theorem typeKind {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (h : HasType d g m a) : HasKind d a .star := by
  induction h with
  | var loc ka => exact ka
  | lam ka _ ih => exact .arr ka ih
  | app hf hu ihf ihu =>
    cases ihf with
    | arr _ hb => exact hb
  | gen _ ih => exact .all ih
  | inst ht ka iht =>
    cases iht with
    | all hb =>
      exact Q001Basis.kindSub hb (by
        intro i l atI
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero] at atI
          cases atI
          simpa using ka
        | succ i =>
          simp only [List.getElem?_cons_succ] at atI
          exact .var atI)
  | conv ht eq hk iht => exact hk

private def left : Ty := .abs .star (.abs .star (.var 1))
private def right : Ty := .abs .star (.abs .star (.var 0))

private theorem leftKind : HasKind [] left binary := by
  exact .abs (.abs (.var rfl))

private theorem rightKind : HasKind [] right binary := by
  exact .abs (.abs (.var rfl))

private theorem inputKindTry (m n : Nat) :
    HasKind [] (instantiate (pairInputTy m n) left) .star := by
  unfold pairInputTy pairSub pairAt pFamily prepend
  kind_check

private theorem inputRightKind (m n : Nat) :
    HasKind [] (instantiate (pairInputTy m n) right) .star := by
  unfold pairInputTy pairSub pairAt pFamily prepend right
  kind_check

private theorem lookupAppend {xs ys : List Ty} {i : Nat} {a : Ty}
    (h : xs[i]? = some a) : (xs ++ ys)[i]? = some a := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simpa using h
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact ih h

private theorem appendWeak (h : HasType d g m a) (extra : List Ty) :
    HasType d (g ++ extra) m a := by
  induction h generalizing extra with
  | var loc ka => exact .var (lookupAppend loc) ka
  | lam ka _ ih => exact .lam ka (ih extra)
  | app hf hu ihf ihu => exact .app (ihf extra) (ihu extra)
  | gen _ ih => exact .gen (by simpa using ih (extra.map (Ty.rename Nat.succ)))
  | inst ht ka ih => exact .inst (ih extra) ka
  | conv ht eq hk ih => exact .conv (ih extra) eq hk

private theorem inputAtKind (m n : Nat) (c : Ty) (hc : HasKind [] c binary) :
    HasKind [] (instantiate (pairInputTy m n) c) .star := by
  have hk : HasKind [] (.all binary (.arr (pairInputTy m n) (pairOutputTy m n))) .star := by
    simpa [pairCommonTy] using (typeKind (pairCommon m n))
  cases hk with
  | all hbody =>
    cases hbody with
    | arr hi ho =>
      change HasKind [] (Ty.subst (fun | 0 => c | i + 1 => .var i)
        (pairInputTy m n)) .star
      exact Q001Basis.kindSub hi (by
        intro i l atI
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero] at atI
          cases atI
          exact hc
        | succ i =>
          simp only [List.getElem?_cons_succ] at atI
          exact .var atI)

private theorem outputAtKind (m n : Nat) (c : Ty) (hc : HasKind [] c binary) :
    HasKind [] (instantiate (pairOutputTy m n) c) .star := by
  have hk : HasKind [] (.all binary (.arr (pairInputTy m n) (pairOutputTy m n))) .star := by
    simpa [pairCommonTy] using (typeKind (pairCommon m n))
  cases hk with
  | all hbody =>
    cases hbody with
    | arr hi ho =>
      change HasKind [] (Ty.subst (fun | 0 => c | i + 1 => .var i)
        (pairOutputTy m n)) .star
      exact Q001Basis.kindSub ho (by
        intro i l atI
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero] at atI
          cases atI
          exact hc
        | succ i =>
          simp only [List.getElem?_cons_succ] at atI
          exact .var atI)

private def kNorm : Ty :=
  .all .star (.all .star
    (.arr (.var 1) (.arr D (.var 1))))

private def peelNorm : Ty :=
  .all .star (.all .star
    (.arr (.arr D (.var 0)) (.var 0)))

private theorem kNormTyped : HasType [] [] Term.kestrel kNorm := by
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam (.var rfl)
  apply HasType.lam (by kind_check)
  exact .var rfl (by kind_check)

private theorem peelNormTyped :
    HasType [] [D] (.lam (.app (.var 0) (.var 1))) peelNorm := by
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam (by kind_check)
  apply HasType.app
  · exact .var rfl (by kind_check)
  · apply HasType.var
    · simp [D, Ty.rename, upRen]
    · kind_check

private theorem cancelTy (x y : Ty) : instantiate (x.rename Nat.succ) y = x := by
  unfold instantiate
  rw [Q006Confluence.tySR]
  exact Q006Confluence.tyIdentity _

private theorem projectLeft (a b : Ty) :
    Conv (Ty.app (Ty.app left a) b) a := by
  unfold left
  apply Conv.trans (Conv.app Conv.beta Conv.refl)
  apply Conv.trans Conv.beta
  change Conv (instantiate (a.rename Nat.succ) b) a
  rw [cancelTy]
  exact Conv.refl

private theorem projectRight (a b : Ty) :
    Conv (Ty.app (Ty.app right a) b) b := by
  unfold right
  exact .trans (.app .beta .refl) .beta

private theorem prependBeta (x : Ty) :
    Conv (Ty.app prepend x) (Ty.arr D x) := by
  unfold prepend
  exact Conv.beta

private theorem kConv : Conv kNorm (bidirTy left prepend) := by
  unfold kNorm bidirTy left prepend
  simp [Ty.rename, upRen]
  apply Conv.all
  apply Conv.all
  apply Conv.arr
  · exact (projectLeft _ _).sym
  · exact Conv.trans (prependBeta _).sym (projectLeft _ _).sym

private theorem peelConv : Conv peelNorm (bidirTy right prepend) := by
  unfold peelNorm bidirTy right prepend
  simp [Ty.rename, upRen]
  apply Conv.all
  apply Conv.all
  apply Conv.arr
  · exact Conv.trans (prependBeta _).sym (projectRight _ _).sym
  · exact (projectRight _ _).sym

private theorem inputLeftConv (m n : Nat) :
    Conv (bidirTy left prepend) (instantiate (pairInputTy m n) left) := by
  unfold pairInputTy pairSub pairAt pFamily prepend bidirTy left
  simp [instantiate, Ty.rename, Ty.subst, upRen, liftSub]
  refine Conv.trans ?_ (Conv.sym (Conv.beta (k := unary)))
  conv_norm

private theorem inputRightConv (m n : Nat) :
    Conv (bidirTy right prepend) (instantiate (pairInputTy m n) right) := by
  unfold pairInputTy pairSub pairAt pFamily prepend bidirTy right
  simp [instantiate, Ty.rename, Ty.subst, upRen, liftSub]
  refine Conv.trans ?_ (Conv.sym (Conv.beta (k := unary)))
  conv_norm

private theorem peelNormCtx (m n : Nat) :
    HasType [] [pairCommonTy m n, D]
      (.lam (.app (.var 0) (.var 2))) peelNorm := by
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam (by kind_check)
  apply HasType.app
  · exact .var rfl (by kind_check)
  · apply HasType.var
    · simp [D, Ty.rename, upRen]
    · kind_check

private theorem pairUse (m n : Nat) :
    HasType [] []
      (Q089Rechoose.use (.app (numeral m) (numeral n)))
      (.arr D (instantiate (pairOutputTy m n) left)) := by
  let pairTy := pairCommonTy m n
  let pairTerm : Term := .app (numeral m) (numeral n)
  have pairKind : HasKind [] pairTy .star := by
    exact typeKind (pairCommon m n)
  have pairAtD : HasType [] [D] pairTerm pairTy := by
    exact appendWeak (pairCommon m n) [D]
  have nVar : HasType [] [pairTy, D] (.var 0) pairTy :=
    .var rfl pairKind
  have kBase : HasType [] [pairTy, D] Term.kestrel kNorm :=
    appendWeak kNormTyped [pairTy, D]
  have kArg : HasType [] [pairTy, D] Term.kestrel
      (instantiate (pairInputTy m n) left) := by
    exact HasType.conv kBase
      (Conv.trans kConv (inputLeftConv m n))
      (inputAtKind m n left leftKind)
  have nLeft := nVar.inst leftKind
  have push : HasType [] [pairTy, D]
      (.app (.var 0) Term.kestrel)
      (instantiate (pairOutputTy m n) left) := by
    simpa [pairTy, pairCommonTy, instantiate, Ty.subst] using
      (HasType.app nLeft kArg)
  have peelArg : HasType [] [pairTy, D]
      (.lam (.app (.var 0) (.var 2)))
      (instantiate (pairInputTy m n) right) := by
    exact HasType.conv (peelNormCtx m n)
      (Conv.trans peelConv (inputRightConv m n))
      (inputAtKind m n right rightKind)
  have nRight := nVar.inst rightKind
  have peel : HasType [] [pairTy, D]
      (.app (.var 0) (.lam (.app (.var 0) (.var 2))))
      (instantiate (pairOutputTy m n) right) := by
    simpa [pairTy, pairCommonTy, instantiate, Ty.subst] using
      (HasType.app nRight peelArg)
  let outRight := instantiate (pairOutputTy m n) right
  have nVarZ : HasType [] [outRight, pairTy, D] (.var 1) pairTy :=
    .var rfl pairKind
  have kBaseZ : HasType [] [outRight, pairTy, D] Term.kestrel kNorm :=
    appendWeak kNormTyped [outRight, pairTy, D]
  have kArgZ : HasType [] [outRight, pairTy, D] Term.kestrel
      (instantiate (pairInputTy m n) left) := by
    exact HasType.conv kBaseZ
      (Conv.trans kConv (inputLeftConv m n))
      (inputAtKind m n left leftKind)
  have nLeftZ := nVarZ.inst leftKind
  have pushZ : HasType [] [outRight, pairTy, D]
      (.app (.var 1) Term.kestrel)
      (instantiate (pairOutputTy m n) left) := by
    simpa [outRight, pairTy, pairCommonTy, instantiate, Ty.subst] using
      (HasType.app nLeftZ kArgZ)
  have funPush : HasType [] [pairTy, D]
      (.lam (.app (.var 1) Term.kestrel))
      (.arr outRight (instantiate (pairOutputTy m n) left)) :=
    .lam (outputAtKind m n right rightKind) pushZ
  have body : HasType [] [pairTy, D]
      (.app (.lam (.app (.var 1) Term.kestrel))
        (.app (.var 0) (.lam (.app (.var 0) (.var 2)))))
      (instantiate (pairOutputTy m n) left) :=
    .app funPush peel
  have lamN : HasType [] [D]
      (.lam (.app (.lam (.app (.var 1) Term.kestrel))
        (.app (.var 0) (.lam (.app (.var 0) (.var 2))))))
      (.arr pairTy (instantiate (pairOutputTy m n) left)) :=
    .lam pairKind body
  have applied : HasType [] [D]
      (.app (.lam (.app (.lam (.app (.var 1) Term.kestrel))
        (.app (.var 0) (.lam (.app (.var 0) (.var 2)))))) pairTerm)
      (instantiate (pairOutputTy m n) left) :=
    .app lamN pairAtD
  have final := HasType.lam (by kind_check) applied
  simpa [Q089Rechoose.use, pairTerm] using final

theorem pair00 :
    ∃ t, HasType [] []
      (Q089Rechoose.use (.app (numeral 0) (numeral 0))) t :=
  ⟨_, pairUse 0 0⟩

theorem pair01 :
    ∃ t, HasType [] []
      (Q089Rechoose.use (.app (numeral 0) (numeral 1))) t :=
  ⟨_, pairUse 0 1⟩

theorem pair10 :
    ∃ t, HasType [] []
      (Q089Rechoose.use (.app (numeral 1) (numeral 0))) t :=
  ⟨_, pairUse 1 0⟩

theorem pair22 :
    ∃ t, HasType [] []
      (Q089Rechoose.use (.app (numeral 2) (numeral 2))) t :=
  ⟨_, pairUse 2 2⟩

/-- Every numeral pair is accepted by the original unreduced `use` term.

The existential keeps the result type abstract at the public boundary while
`pairCommon` above exposes the single declaration used for both projections.
-/
theorem allPairs (m n : Nat) :
    ∃ t, HasType [] []
      (Q089Rechoose.use (.app (numeral m) (numeral n))) t :=
  ⟨_, pairUse m n⟩

end Problem5.Work.Q090NumeralTrees
