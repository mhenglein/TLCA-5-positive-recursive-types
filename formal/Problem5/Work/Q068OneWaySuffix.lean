import Problem5.Work.Q068OneWayK
import Problem5.Work.Q039LinearExpansion
import Problem5.Work.Q010

namespace Problem5.Work.Q068OneWaySuffix

open Omega Q006Confluence Q048OpenTails Q013
open Q010 (unary)

/-- The suffix expression b lives under the result binder R. -/
def pack (n : Nat) (b : Ty) := Ty.all .star (prefixTy n b)
abbrev fr := Ty.app (.var 1) (.var 0)
def middle (k h : Nat) := Ty.all unary (.arr (pack k fr) (pack h fr))

private theorem prefixKind (n : Nat) (hb : HasKind d b .star) : HasKind d (prefixTy n b) .star := by
  induction n with
  | zero => exact hb
  | succ n ih => exact .all (.arr (.var rfl) (Q001Basis.kindRen ih (fun _ _ h => h)))

theorem packKind (n : Nat) (hb : HasKind (.star :: d) b .star) : HasKind d (pack n b) .star :=
  .all (prefixKind n hb)

theorem middleKind (k h : Nat) : HasKind d (middle k h) .star := by
  have kfr : HasKind (.star :: unary :: d) fr .star := .app (.var rfl) (.var rfl)
  exact .all (.arr (packKind k kfr) (packKind h kfr))

private theorem prefixSub (n : Nat) (t : Ty) (s : Nat → Ty) :
    (prefixTy n t).subst s = prefixTy n (t.subst s) := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih => simp only [prefixTy, Ty.subst, liftSub, tySR, ←ih t s, tyRS]

private theorem prefixConv (n : Nat) (e : Conv a b) : Conv (prefixTy n a) (prefixTy n b) := by
  induction n with
  | zero => exact e
  | succ n ih => exact .all (.arr .refl (Q023Normalization.convRename ih Nat.succ))

private theorem prefixAdd (k p : Nat) (b : Ty) :
    prefixTy k (prefixTy p b) = prefixTy (k+p) b := by
  induction k with
  | zero => simp [prefixTy]
  | succ k ih => simp [prefixTy,Nat.succ_add,ih]

private theorem shiftCancel (b : Ty) :
    instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
  simp only [instantiate,tySR]
  apply Eq.trans _ (tyIdentity b)
  congr 1
  funext i
  cases i <;> rfl

private theorem offset (k p : Nat) (b : Ty) :
    Conv (instantiate (pack k fr) (.abs .star (prefixTy p b))) (pack (k+p) b) := by
  apply Conv.all
  simp only [prefixSub,Ty.subst,fr,liftSub,Ty.rename]
  rw [← prefixAdd]
  apply prefixConv
  exact (Conv.beta).trans (by rw [shiftCancel]; exact .refl)

/-- A single higher-kinded declaration can be used at every additional offset and suffix. -/
theorem applyOffset (op : HasType d g f (middle k h)) (hb : HasKind (.star :: d) b .star)
    (arg : HasType d g u (pack (k+p) b)) : HasType d g (.app f u) (pack (h+p) b) := by
  have opened := op.inst (HasKind.abs (prefixKind p hb))
  have cast : Conv (instantiate (.arr (pack k fr) (pack h fr)) (.abs .star (prefixTy p b)))
      (.arr (pack (k+p) b) (pack (h+p) b)) := .arr (offset k p b) (offset h p b)
  exact .app (.conv opened cast (.arr (packKind _ hb) (packKind _ hb))) arg

/-- An arbitrary lambda which ignores one argument prepends one universal input. -/
theorem push (arg : HasType d g u (pack n b)) :
    HasType d g (.lam (renameTerm Nat.succ u)) (pack (n+1) b) := by
  have inner := Q015Reduction.typeLiftFull (IdentitySpectrum.freshUniversal arg) .star
  exact .gen (.gen (.lam (.var rfl) (Q039LinearExpansion.weakenRen inner Nat.succ (fun _ => rfl))))

/-- A real operand of any proper type spends one universal input. -/
theorem pop (fn : HasType d g f (pack (n+1) b)) (arg : HasType d g u a) :
    HasType d g (.app f u) (pack n b) := by
  have fresh := IdentitySpectrum.freshUniversal fn
  have lifted := Q015Reduction.typeLiftFull arg .star
  have applied := (fresh.inst (Q012.resultKind lifted)).app lifted
  apply HasType.gen
  simpa [prefixTy,instantiate,Ty.subst,tySR,tyIdentity] using applied

theorem kestrelMiddle (k : Nat) : HasType d g Term.kestrel (middle k (k+1)) := by
  have kp := packKind (d := unary :: d) k (show HasKind (.star :: unary :: d) fr .star from .app (.var rfl) (.var rfl))
  exact .gen (.lam kp (push (.var rfl kp)))

/-- A producer that actually uses its input, at every positive input rank. -/
theorem peelMiddle (k : Nat) : HasType d g (.lam (.app (.var 0) Term.identity)) (middle (k+1) k) := by
  have kp := packKind (d := unary :: d) (k+1) (show HasKind (.star :: unary :: d) fr .star from .app (.var rfl) (.var rfl))
  have ident {env : List Ty} {ks : List Kind} : HasType ks env Term.identity (.all .star (.arr (.var 0) (.var 0))) :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact .gen (.lam kp (pop (.var rfl kp) ident))

private theorem middleRen (k h : Nat) (r : Nat → Nat) : (middle k h).rename r = middle k h := by
  simp [middle,pack,Ty.rename,prefixRen,fr,upRen]

/-- A higher-order client may reuse a single middle declaration at growing offsets. -/
theorem numeralMiddle (n k delta : Nat) :
    HasType d g (Q010.numeral n) (.arr (middle k (k+delta)) (middle k (k+n*delta))) := by
  apply HasType.lam (middleKind _ _)
  apply HasType.gen
  have kr : HasKind (.star :: unary :: d) fr .star := .app (.var rfl) (.var rfl)
  apply HasType.lam (packKind k kr)
  induction n with
  | zero => simpa [Q010.iterTerm] using
      (HasType.var (i := 0) rfl (packKind k kr) :
        HasType _ (pack k fr :: List.map (Ty.rename Nat.succ) (middle k (k+delta) :: g))
          (.var 0) (pack k fr))
  | succ n ih =>
    have op : HasType (unary :: d)
        (pack k fr :: List.map (Ty.rename Nat.succ) (middle k (k+delta) :: g))
        (.var 1) (middle k (k+delta)) := .var (by simp [middleRen]) (middleKind _ _)
    simpa [Q010.iterTerm,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      applyOffset (p := n*delta) op kr ih

/-- A fresh opaque suffix F R cannot be called, even with full constructor conversion. -/
theorem opaqueNotArrow (decl : g[i]? = some fr) :
    ¬ HasType (.star :: unary :: d) g (.var i) (.arr a b) := by
  intro ht
  have kfr : HasKind (.star :: unary :: d) fr .star := .app (.var rfl) (.var rfl)
  have ne : Q017IdentityTypes.Neutral fr := .app (.var 1)
  obtain ⟨ks,cv⟩ := (Q017IdentityTypes.rigidVariable decl kfr (Q012.resultKind ht)
    (Q017IdentityTypes.neutralNoUniversal ne)).mp ht
  cases ks with
  | cons => exact arrNotAll cv
  | nil =>
    have norm : Q020Spine.BetaNormal fr := .app .var .var (by intro k t eq; cases eq)
    obtain ⟨_,_,impossible,_,_⟩ := Q020Spine.normalArrView norm cv.sym
    cases impossible

end Problem5.Work.Q068OneWaySuffix
