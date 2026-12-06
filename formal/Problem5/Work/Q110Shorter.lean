import Problem5.Work.Q109Separation

namespace Problem5.Work.Q110Shorter

open Omega
open Q055PushPeel (atom R step)
open Q038SourceSemantics

/-! A one-node-shorter callback removes the unused seed binder. -/

def callback : Term :=
  .lam (.app (.var 0)
    (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))

def body : Term :=
  .app (.var 0)
    (.lam (.app (.var 0)
      (.app (.var 2) (.app (.var 1) Term.kestrel))))

def witness : Term := .lam (.app (.lam body) callback)

theorem callbackNotPositive : ¬ Positive.HasType g callback t := by
  intro h
  have eqs := Q038SourceSemantics.sourceEquations h (fun _ _ => False)
  change Equations (List.map (fun t => denote t (fun _ _ => False)) g)
      (.lam (.app (.var 0)
        (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))) (denote t (fun _ _ => False)) at eqs
  simp only [Equations, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at eqs
  obtain ⟨a, b, root, c, fn, arg, z, e, lamEq, inner, d, fn2, arg2,
    f, fn3, arg3, zEq⟩ := eqs
  grind only [→ arrowInj, → noInputLoop]

theorem size : Q039LinearExpansion.nodes witness = 24 := rfl

private theorem appCallbackAt (h : Positive.HasType g m t)
    (eq : m = .app (.lam body) callback) :
    ∃ a b, Positive.HasType g (.lam body) (.arr a b) ∧
      Positive.HasType g callback a := by
  induction h with
  | var | lam => cases eq
  | app hf hu _ _ => cases eq; exact ⟨_, _, hf, hu⟩
  | fold _ _ ih => exact ih eq
  | unfold _ ih => exact ih eq

private theorem callbackAt (h : Positive.HasType g m t) (eq : m = witness) :
    ∃ a b, Positive.HasType (a :: g) callback b := by
  induction h with
  | var | app => cases eq
  | lam _ hb _ =>
    cases eq
    obtain ⟨a, b, _, hc⟩ := appCallbackAt hb rfl
    exact ⟨_, _, hc⟩
  | fold _ _ ih => exact ih eq
  | unfold _ ih => exact ih eq

theorem noPositive : ¬ Positive.Typable witness := by
  rintro ⟨g, a, good, h⟩
  obtain ⟨_, _, callbackTyping⟩ := callbackAt h rfl
  exact callbackNotPositive callbackTyping

/-! A shorter callback has one syntactic gap and changes the result interface
    from `step` to `R`.  Its positive and unrestricted typings are checked
    separately; the complete 22-node client refutation is
    `Q110OneGapTarget.shortWitnessOmega`. -/

def shortGapBody : Term :=
  .app (.var 1) (.lam (.app (.var 2) (.var 1)))

def shortCallback : Term := .lam (.lam shortGapBody)

def shortClientBody : Term :=
  .app (.var 0) (.lam (.app (.var 0)
    (.app (.var 2) (.app (.var 1) Term.identity))))

def shortWitness : Term := .lam (.app (.lam shortClientBody) shortCallback)

theorem shortGap :
    Q109GapSpines.Gap 1 1 shortGapBody :=
  .use (.binder .call)

theorem shortNoZeroGap :
    ¬ Q109GapSpines.Gap 1 0 shortGapBody := by
  intro h
  cases h with
  | use out => cases out
  | fn inner => cases inner
  | arg inner =>
    cases inner with
    | binder inner =>
      cases inner with
      | use out => cases out
      | fn inner => cases inner
      | arg inner => cases inner

theorem shortCallbackPositive :
    Positive.HasType ctx shortCallback (.arr step step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := R) (.var rfl rfl)
  apply Positive.HasType.fold (b := .arr (.var 1) (.var 0)) rfl
  apply Positive.HasType.lam rfl
  exact Positive.HasType.app (.var rfl rfl) (.var rfl rfl)

theorem shortPositive :
    Positive.HasType [] shortWitness (.arr (.arr step atom) step) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := .arr step step)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := atom)
      (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl))
    apply Positive.HasType.app (a := step) (.var rfl rfl)
    exact .app (.var rfl rfl) (.lam rfl (.var rfl rfl))
  · exact shortCallbackPositive

theorem shortSize : Q039LinearExpansion.nodes shortWitness = 22 := rfl

theorem shortPositiveTypable : Positive.Typable shortWitness :=
  ⟨[], _, by simp, shortPositive⟩

theorem shortClosed : Q001Basis.InScope 0 shortWitness :=
  Q001Basis.scopeOfPositive shortPositive

/-! The one-gap candidate is target-typable.  We keep one base constructor
    variable O in the kind context and quantify the higher-kinded T inside the
    callback.  Write S X = O → X. -/

abbrev omegaO : Omega.Ty := .var 0
abbrev omegaK : Omega.Kind := .arr .star .star

def omegaG (o t : Omega.Ty) : Omega.Ty :=
  .all .star (.arr
    (.arr (o.rename Nat.succ) ((t.rename Nat.succ).app (.var 0)))
    ((t.rename Nat.succ).app (.arr (o.rename Nat.succ) (.var 0))))

def omegaH (o t : Omega.Ty) : Omega.Ty :=
  .all .star (.arr
    (.arr (o.rename Nat.succ) ((t.rename Nat.succ).app (.var 0)))
    ((t.rename Nat.succ).app
      (.arr (o.rename Nat.succ) (.arr (o.rename Nat.succ) (.var 0)))))

abbrev omegaF : Omega.Ty :=
  .all omegaK (.arr (omegaG (.var 1) (.var 0)) (omegaH (.var 1) (.var 0)))

private theorem omegaShift (h : Omega.HasKind d t k) :
    Omega.HasKind (j :: d) (t.rename Nat.succ) k :=
  Q001Basis.kindRen h (fun _ _ e => e)

theorem omegaGKind (ko : Omega.HasKind d o .star)
    (kt : Omega.HasKind d t omegaK) : Omega.HasKind d (omegaG o t) .star := by
  apply Omega.HasKind.all
  apply Omega.HasKind.arr
  · apply Omega.HasKind.arr
    · exact omegaShift ko
    · exact .app (omegaShift kt) (.var rfl)
  · exact .app (omegaShift kt) (.arr (omegaShift ko) (.var rfl))

theorem omegaHKind (ko : Omega.HasKind d o .star)
    (kt : Omega.HasKind d t omegaK) : Omega.HasKind d (omegaH o t) .star := by
  apply Omega.HasKind.all
  apply Omega.HasKind.arr
  · apply Omega.HasKind.arr
    · exact omegaShift ko
    · exact .app (omegaShift kt) (.var rfl)
  · exact .app (omegaShift kt)
      (.arr (omegaShift ko) (.arr (omegaShift ko) (.var rfl)))

theorem omegaOKind : Omega.HasKind [.star] omegaO .star := .var rfl

theorem omegaFKind : Omega.HasKind [.star] omegaF .star := by
  apply Omega.HasKind.all
  apply Omega.HasKind.arr
  · exact omegaGKind (.var rfl) (.var rfl)
  · exact omegaHKind (.var rfl) (.var rfl)

theorem shortCallbackOmega :
    Omega.HasType [.star] ctx shortCallback omegaF := by
  apply Omega.HasType.gen
  have ko : Omega.HasKind [omegaK, .star] (.var 1) .star := .var rfl
  have kt : Omega.HasKind [omegaK, .star] (.var 0) omegaK := .var rfl
  apply Omega.HasType.lam (omegaGKind ko kt)
  apply Omega.HasType.gen
  have ko' : Omega.HasKind [.star, omegaK, .star] (.var 2) .star := .var rfl
  have kt' : Omega.HasKind [.star, omegaK, .star] (.var 1) omegaK := .var rfl
  apply Omega.HasType.lam
  · apply Omega.HasKind.arr
    · exact ko'
    · exact .app kt' (.var rfl)
  let argTy : Omega.Ty := .arr (Omega.Ty.var 2)
    ((Omega.Ty.var 1).app (.arr (Omega.Ty.var 2) (Omega.Ty.var 0)))
  apply Omega.HasType.app (a := argTy)
  · have g : Omega.HasType [.star, omegaK, .star]
        ((.arr (Omega.Ty.var 2) ((Omega.Ty.var 1).app (Omega.Ty.var 0))) ::
          (omegaG (Omega.Ty.var 1) (Omega.Ty.var 0)).rename Nat.succ ::
          (ctx.map (Omega.Ty.rename Nat.succ)).map (Omega.Ty.rename Nat.succ))
        (Term.var 1) ((omegaG (Omega.Ty.var 1) (Omega.Ty.var 0)).rename Nat.succ) := by
      exact Omega.HasType.var rfl
        (omegaShift (omegaGKind (d := [omegaK, .star]) (o := .var 1) (t := .var 0)
          (Omega.HasKind.var rfl) (Omega.HasKind.var rfl)))
    have sx : Omega.HasKind [.star, omegaK, .star]
        (.arr (Omega.Ty.var 2) (Omega.Ty.var 0)) .star :=
      .arr ko' (.var rfl)
    simpa [argTy, omegaG, Omega.Ty.rename, Omega.Ty.subst, Omega.liftSub,
      Omega.instantiate, upRen] using g.inst sx
  · apply Omega.HasType.lam ko'
    apply Omega.HasType.app
    · have g : Omega.HasType [.star, omegaK, .star]
          (Omega.Ty.var 2 ::
            (.arr (Omega.Ty.rename Nat.succ (Omega.Ty.var 1))
              ((Omega.Ty.rename Nat.succ (Omega.Ty.var 0)).app (Omega.Ty.var 0))) ::
            (List.map (Omega.Ty.rename Nat.succ)
              (omegaG (Omega.Ty.var 1) (Omega.Ty.var 0) ::
                (ctx.map (Omega.Ty.rename Nat.succ)))))
          (Term.var 2) ((omegaG (Omega.Ty.var 1) (Omega.Ty.var 0)).rename Nat.succ) := by
        exact Omega.HasType.var (by simp)
          (omegaShift (omegaGKind (d := [omegaK, .star]) (o := .var 1) (t := .var 0)
            (Omega.HasKind.var rfl) (Omega.HasKind.var rfl)))
      have sx : Omega.HasKind [.star, omegaK, .star]
          (Omega.Ty.var 0) .star :=
        Omega.HasKind.var rfl
      simpa [argTy, omegaG, Omega.Ty.rename, Omega.Ty.subst, Omega.liftSub,
        Omega.instantiate, upRen] using g.inst sx
    · have ky : Omega.HasKind [.star, omegaK, .star]
          ((Omega.Ty.rename Nat.succ (Omega.Ty.var 1)).arr
            ((Omega.Ty.rename Nat.succ (Omega.Ty.var 0)).app (Omega.Ty.var 0))) .star := by
        simpa [Omega.Ty.rename] using
          (Omega.HasKind.arr ko' (.app kt' (Omega.HasKind.var rfl)))
      exact Omega.HasType.var (by simp [Omega.Ty.rename]) ky

end Problem5.Work.Q110Shorter
