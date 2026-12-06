import Problem5.Work.Q097PendingSupply
import Problem5.Work.Q015Reduction

namespace Problem5.Work.Q097PendingOmega

open Omega Q006Confluence Q062SpineReplay Q097PendingSupply
open Q013 (renameTerm)

/-- Transport the final application even when its derivation uses constructor
    generalization, instantiation or conversion after the application rule. -/
private theorem lastArg (h : HasType d e w t) (ctx : e = a :: g)
    (eq : w = .app f (renameTerm Nat.succ v)) (hu : HasType d g u a) (ka : HasKind d a .star)
    (recv : ∀ {d a g t}, HasType d (a :: g) f t → HasType d g u a → HasKind d a .star →
      HasType d g orig t) : HasType d g (.app orig v) t := by
  induction h generalizing a g with
  | var | lam => cases eq
  | app fn arg =>
    cases eq
    cases ctx
    exact .app (recv fn hu ka) (Q039LinearExpansion.undoRen arg v Nat.succ rfl (fun _ => rfl))
  | @gen k d m t e inner ih =>
    apply HasType.gen
    exact ih (a := a.rename Nat.succ) (by simp [ctx]) eq (Q015Reduction.typeLiftFull hu k)
      (Q001Basis.kindRen ka (fun _ _ loc => loc))
  | inst _ good ih => exact .inst (ih ctx eq hu ka) good
  | conv _ cv good ih => exact .conv (ih ctx eq hu ka) cv good

private theorem replay (vs : List Term) : ∀ {d a g b u t},
    HasType d (a :: g) (apps b (vs.map (renameTerm Nat.succ))) t →
    HasType d g u a → HasKind d a .star → HasType d g (apps (.app (.lam b) u) vs) t := by
  apply reverseInduction (P := fun xs => ∀ {d a g b u t},
    HasType d (a :: g) (apps b (xs.map (renameTerm Nat.succ))) t →
    HasType d g u a → HasKind d a .star → HasType d g (apps (.app (.lam b) u) xs) t)
  · intro d a g b u t hb hu ka
    exact .app (.lam ka hb) hu
  · intro xs v ih d a g b u t hb hu ka
    simp only [List.map_append,List.map_singleton,apps_append,apps_cons,apps_nil] at hb ⊢
    exact lastArg hb rfl rfl hu ka (fun hf hx kd => ih hf hx kd)

private theorem back (typed : HasType d g n t) (step : Move m n) : HasType d g m t := by
  induction typed generalizing m with
  | var => cases step
  | lam ka body ih => cases step with | lam sub => exact .lam ka (ih sub)
  | app fn arg ihf ihu =>
    cases step with
    | root b u vs =>
      obtain ⟨v,eq,view⟩ := Q015Reduction.lambdaView fn
      cases view with
      | all => exact False.elim (arrNotAll eq)
      | arrow ka hb =>
        obtain ⟨dom,cod⟩ := arrInjective eq
        have old := replay vs hb (.conv arg dom ka) ka
        cases Q012.resultKind fn with
        | arr _ kt => exact .conv old (.sym cod) kt
    | left sub => exact .app (ihf sub) arg
    | right sub => exact .app fn (ihu sub)
  | gen _ ih => exact .gen (ih step)
  | inst _ ka ih => exact .inst (ih step) ka
  | conv _ cv ka ih => exact .conv (ih step) cv ka

/-- The original retains every Fω type proved after a finite sequence of moves.
    The term context, kind context and result type are all fixed. -/
theorem omegaOriginal (steps : Moves m n) (typed : HasType d g n t) : HasType d g m t := by
  induction steps with
  | refl => exact typed
  | next step _ ih => exact back (ih typed) step

/-- The comparison also holds for existential typability in the published problem. -/
theorem typableOriginal (steps : Moves m n) (typed : Omega.Typable n) : Omega.Typable m := by
  obtain ⟨d,g,t,ctx,ht⟩ := typed
  exact ⟨d,g,t,ctx,omegaOriginal steps ht⟩

end Problem5.Work.Q097PendingOmega
