import Problem5.Work.Q090IteratedMethod
import Problem5.Work.Q102PureIteratorFamily

namespace Problem5.Work.Q090TreeComposition

open Omega
open Q010 (iterTerm numeral)
open Q012 (NumeralTree)
open Q090ShapeReduction (value)
open Q090NumeralTrees
open Q090IteratedMethod

private abbrev binary := Kind.arr .star (.arr .star .star)
private abbrev unary := Kind.arr .star .star

local macro "conv_norm" : tactic =>
  `(tactic| repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr
                          | apply Conv.abs | apply Conv.app | exact Conv.beta
                          | apply Conv.trans Conv.beta)

/-! This file owns the two-rail half of the tree induction.  The first half,
    which types every raw tree as an iterator at an arbitrary kind, is
    imported from `Q090IteratedMethod`. -/

def bidirTy (c h : Ty) : Ty :=
  .all .star (.all .star
    (.arr
      (.app (.app (c.rename (fun i => i + 2)) (.var 1))
        (.app (h.rename (fun i => i + 2)) (.var 0)))
      (.app (.app (c.rename (fun i => i + 2))
          (.app (h.rename (fun i => i + 2)) (.var 1))) (.var 0))))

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

theorem bidirTyRename (c h : Ty) (r : Nat → Nat) :
    (bidirTy c h).rename r = bidirTy (c.rename r) (h.rename r) := by
  simp [bidirTy, Ty.rename, upRen, Q006Confluence.tyRR, Nat.add_assoc]

private theorem iterKind (hf : HasKind d f (.arr k k)) (hx : HasKind d x k) :
    HasKind d (iterTy f x n) k := by
  induction n with
  | zero => exact hx
  | succ n ih => exact .app hf ih

theorem bidirKind (hc : HasKind d c binary) (hh : HasKind d h unary) :
    HasKind d (bidirTy c h) .star := by
  apply HasKind.all
  apply HasKind.all
  apply HasKind.arr
  · exact .app (.app (kindRen hc (by intro i l e; simp; omega)) (.var rfl))
      (.app (kindRen hh (by intro i l e; simp; omega)) (.var rfl))
  · exact .app (.app (kindRen hc (by intro i l e; simp; omega))
      (.app (kindRen hh (by intro i l e; simp; omega)) (.var rfl))) (.var rfl)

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

/-! `shortPower` removes the useless eta expansion at exponent one.  This
    matters at a zero outer numeral: conversion is beta conversion only, so
    `H` and `λx.H x` are not interchangeable. -/

def shortPower (h : Ty) : Nat → Ty
  | 0 => .abs .star (.var 0)
  | 1 => h
  | n + 2 => .abs .star (iterTy (h.rename Nat.succ) (.var 0) (n + 2))

def bidirNumeralTy (c : Ty) (n : Nat) : Ty :=
  .all unary
    (.arr (bidirTy (c.rename Nat.succ) (.var 0))
      (bidirTy (c.rename Nat.succ) (shortPower (.var 0) n)))

private def longBidirNumeralTy (c : Ty) (n : Nat) : Ty :=
  .all unary
    (.arr (bidirTy (c.rename Nat.succ) (.var 0))
      (bidirTy (c.rename Nat.succ) (valuePower n)))

private theorem valuePowerKind (n : Nat) :
    HasKind (unary :: d) (valuePower n) unary := by
  apply HasKind.abs
  exact iterKind (.var rfl) (.var rfl)

private theorem shortPowerKind (n : Nat) :
    HasKind (unary :: d) (shortPower (.var 0) n) unary := by
  cases n with
  | zero => exact .abs (.var rfl)
  | succ n =>
    cases n with
    | zero => exact .var rfl
    | succ n =>
      apply HasKind.abs
      exact iterKind (.var rfl) (.var rfl)

theorem bidirNumeralKind (hc : HasKind d c binary) (n : Nat) :
    HasKind d (bidirNumeralTy c n) .star := by
  apply HasKind.all
  apply HasKind.arr
  · apply bidirKind
    · exact kindRen hc (by intro i l h; simp; omega)
    · exact .var rfl
  · apply bidirKind
    · exact kindRen hc (by intro i l h; simp; omega)
    · exact shortPowerKind n

private theorem longBidirNumeralKind (hc : HasKind d c binary) (n : Nat) :
    HasKind d (longBidirNumeralTy c n) .star := by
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

/-! The long leaf proof is copied only for the local, visible interface.  The
    short wrapper below handles the one-step eta case separately. -/

private theorem bidirNumeralLong (hc : HasKind d c binary) (n : Nat) :
    HasType d [] (numeral n) (longBidirNumeralTy c n) := by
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

private theorem bidirNumeralShort (hc : HasKind d c binary) :
    HasType d [] (numeral 0) (bidirNumeralTy c 0) := by
  simpa [bidirNumeralTy, longBidirNumeralTy, shortPower, valuePower, iterTy] using
    (bidirNumeralLong hc 0)

private theorem bidirNumeralOne (hc : HasKind d c binary) :
    HasType d [] (numeral 1) (bidirNumeralTy c 1) := by
  simp only [bidirNumeralTy, shortPower]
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
    exact .app (.app cc (.var rfl)) (.app (.var rfl) (.var rfl)))
  let cc := Ty.rename (fun i => i + 2) (c.rename Nat.succ)
  let ff : Ty := .var 2
  let ctx := [Ty.app (Ty.app cc (.var 1)) (Ty.app ff (.var 0)),
    (bidirTy (c.rename Nat.succ) (.var 0)).rename Nat.succ |>.rename Nat.succ]
  change HasType (Kind.star :: Kind.star :: unary :: d) ctx
    (iterTerm (.var 1) (.var 0) 1)
    (Ty.app (Ty.app cc (Ty.app ff (.var 1))) (.var 0))
  have cck : HasKind (Kind.star :: Kind.star :: unary :: d) cc binary := by
    have hc1 : HasKind (unary :: d) (c.rename Nat.succ) binary :=
      kindRen hc (by
        intro i l h
        cases i with
        | zero => exact h
        | succ i => exact by simpa using h)
    exact kindRen hc1 (by intro i l h; exact by simpa using h)
  have xk : HasKind (Kind.star :: Kind.star :: unary :: d) (.var 1) .star := .var rfl
  have yk : HasKind (Kind.star :: Kind.star :: unary :: d) (.var 0) .star := .var rfl
  have fk : HasKind (Kind.star :: Kind.star :: unary :: d) (.var 2) unary := .var rfl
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
    have raw : HasType (Kind.star :: Kind.star :: unary :: d) ctx (.var 1)
        (((bidirTy (c.rename Nat.succ) (.var 0)).rename Nat.succ).rename Nat.succ) :=
      .var rfl (by rw [opTyEq]; exact bidirKind cck fk)
    rw [opTyEq] at raw
    exact raw
  have op1 := op.inst xk
  have op2 := op1.inst yk
  have step : HasType (Kind.star :: Kind.star :: unary :: d) ctx (.var 1)
      (Ty.arr (Ty.app (Ty.app cc (.var 1)) (Ty.app ff (.var 0)))
        (Ty.app (Ty.app cc (Ty.app ff (.var 1))) (.var 0))) := by
    simpa [bidirTy, instantiate, Ty.subst, Ty.rename, upRen, liftSub,
      Q006Confluence.tySR, Q006Confluence.tyRR, Q006Confluence.tyIdentity,
      Q023Normalization.substVarRename] using op2
  exact .app step
    (.var rfl (.app (.app cck xk) (.app fk yk)))

private theorem bidirNumeral (hc : HasKind d c binary) (n : Nat) :
    HasType d [] (numeral n) (bidirNumeralTy c n) := by
  cases n with
  | zero => exact bidirNumeralShort hc
  | succ n =>
    cases n with
    | zero => exact bidirNumeralOne hc
    | succ n =>
      simpa [bidirNumeralTy, longBidirNumeralTy, shortPower, valuePower, iterTy,
        Ty.rename, upRen] using
        (bidirNumeralLong hc (n + 2))

private def treeOp : NumeralTree → Ty
  | .numeral n => power .star n
  | .app f a => .abs unary (iterTy (treeOp a) (.var 0) (value f))

private theorem treeOpSubst (t : NumeralTree) (s : Nat → Ty) :
    (treeOp t).subst s = treeOp t := by
  induction t generalizing s with
  | numeral n =>
    simp only [treeOp, power, Ty.subst]
    rw [iterTySubst]
    rfl
  | app f a ihf iha =>
    simp only [treeOp, Ty.subst]
    apply congrArg (Ty.abs unary)
    rw [iterTySubst]
    rw [iha (liftSub s)]
    rfl

theorem treeOpKind (t : NumeralTree) : HasKind d (treeOp t) (.arr unary unary) := by
  induction t generalizing d with
  | numeral n =>
    simp only [treeOp]
    exact powerKind (d := d) .star n
  | app f a ihf iha =>
    simp only [treeOp]
    apply HasKind.abs
    exact iterKind
      (iha (d := unary :: d))
      (.var rfl)

private def treeBodyAt : NumeralTree → Ty → Ty
  | .numeral n, h => valuePowerAt h n
  | .app f a, h => iterTy (treeOp a) h (value f)

private theorem treeBodyKind (t : NumeralTree) :
    HasKind (unary :: d) (treeBodyAt t (.var 0)) unary := by
  induction t generalizing d with
  | numeral n => exact valuePowerKind (d := d) n
  | app f a ihf iha =>
    exact iterKind (treeOpKind (d := unary :: d) a) (.var rfl)

private theorem bidirTyCongr (c h₁ h₂ : Ty)
    (body : Conv (h₁.rename (fun i => i + 2)) (h₂.rename (fun i => i + 2))) :
    Conv (bidirTy c h₁) (bidirTy c h₂) := by
  simp only [bidirTy]
  apply Conv.all
  apply Conv.all
  apply Conv.arr
  · exact Conv.app (Conv.app Conv.refl Conv.refl) (Conv.app body Conv.refl)
  · exact Conv.app (Conv.app Conv.refl (Conv.app body Conv.refl)) Conv.refl

def treeBidirTy (c : Ty) (t : NumeralTree) : Ty :=
  .all unary
    (.arr (bidirTy (c.rename Nat.succ) (.var 0))
      (bidirTy (c.rename Nat.succ)
        (.app (treeOp t) (.var 0))))

private theorem iterInstantiate (h : Ty) (n : Nat) :
    (iterTy (.var 1) (.var 0) n).subst
        (liftSub (fun | 0 => h | i + 1 => .var i)) =
      iterTy (h.rename Nat.succ) (.var 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterTy, Ty.subst, liftSub, ih]

private theorem treeOpApplyConv (t : NumeralTree) (h : Ty) :
    Conv (Ty.app (treeOp t) h) (treeBodyAt t h) := by
  induction t generalizing h with
  | numeral n =>
    have beta := Conv.beta (k := unary)
      (b := .abs .star (iterTy (.var 1) (.var 0) n)) (a := h)
    have red : Conv
        (instantiate (.abs .star (iterTy (.var 1) (.var 0) n)) h)
        (valuePowerAt h n) := by
      unfold instantiate
      simp only [Ty.subst]
      apply Conv.abs
      change Conv
        ((iterTy (.var 1) (.var 0) n).subst
          (liftSub (fun | 0 => h | i + 1 => .var i)))
        (iterTy (h.rename Nat.succ) (.var 0) n)
      rw [iterInstantiate]
      exact Conv.refl
    exact Conv.trans beta red
  | app f a ihf iha =>
    have beta := Conv.beta (k := unary)
      (b := iterTy (treeOp a) (.var 0) (value f)) (a := h)
    have red : instantiate (iterTy (treeOp a) (.var 0) (value f)) h =
        iterTy (treeOp a) h (value f) := by
      unfold instantiate
      rw [iterTySubst]
      rw [treeOpSubst]
      rfl
    rw [red] at beta
    simpa [treeOp, treeBodyAt] using beta

private theorem treeBodyRenConv (t : NumeralTree) :
    Conv ((treeBodyAt t (.var 0)).rename (fun i => i + 2))
      ((Ty.app (treeOp t) (.var 0)).rename (fun i => i + 2)) := by
  induction t with
  | numeral n =>
    have h := Q023Normalization.convRename
      ((treeOpApplyConv (.numeral n) (.var 0)).sym)
      (fun i => i + 2)
    simpa [treeBodyAt, Ty.rename] using h
  | app f a ihf iha =>
    have h := Q023Normalization.convRename
      ((treeOpApplyConv (.app f a) (.var 0)).sym)
      (fun i => i + 2)
    simpa [treeOp, treeBodyAt, Ty.rename] using h

theorem treeBidirKind (t : NumeralTree) (hc : HasKind d c binary) :
    HasKind d (treeBidirTy c t) .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact bidirKind (kindRen hc (by intro i l h; simp; omega)) (.var rfl)
  · exact bidirKind (kindRen hc (by intro i l h; simp; omega))
      (.app (treeOpKind (d := unary :: d) t) (.var rfl))

private def pFamily : Ty := .abs unary (bidirTy (.var 1) (.var 0))

private theorem pFamilyKind : HasKind [binary] pFamily (.arr unary .star) := by
  apply HasKind.abs
  apply bidirKind
  · exact .var rfl
  · exact .var rfl

/-! The exact two-rail stack family above is useful for local calculations.  The
    complete original observer is covered by the general family construction
    in `Q102PureIteratorFamily`.  That theorem keeps one declaration for the
    bound tree and specializes its family independently at the two calls. -/

theorem observer (t : NumeralTree) :
    Omega.Typable (Q089Rechoose.use t.term) :=
  (Q102PureIteratorFamily.treeObserver t).2

end Problem5.Work.Q090TreeComposition
