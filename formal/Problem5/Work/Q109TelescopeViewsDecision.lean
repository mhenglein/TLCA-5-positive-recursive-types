import Problem5.Work.Q109TelescopeObstruction
import Problem5.Work.Q109TelescopeViews
import Problem5.Work.Q109SharedDomain

namespace Problem5.Work.Q109TelescopeViewsDecision

open Problem5
open Problem5.Work
open Problem5.Omega
open Q109UnequalGaps Q026Telescope Q109TelescopeViews Q103JointFamily Q015Reduction

private theorem liftWell (p : List Kind) (w : Q109SharedDomain.WellSub d e σ) :
    Q109SharedDomain.WellSub (p ++ d) (p ++ e) (liftN p.length σ) := by
  induction p with
  | nil => exact w
  | cons k p ih =>
      intro i j h
      cases i with
      | zero => exact .var h
      | succ i => exact Q001Basis.kindRen (ih i j h) (fun _ _ e => e)

private theorem closeKind (ks : List Kind) (hb : HasKind (ks.reverse ++ d) t .star) :
    HasKind d (telescope ks t) .star := by
  induction ks generalizing d with
  | nil => exact hb
  | cons k ks ih =>
      exact .all (ih (by simpa [List.reverse_cons, List.append_assoc] using hb))

private theorem openAt
    (h : HasType e g (.lam m) (G.subst σ))
    (ws : Q109SharedDomain.WellSub d e σ)
    (layout : Conv G (telescope ks (.arr a b)))
    (ka : HasKind (ks.reverse ++ d) a .star)
    (kb : HasKind (ks.reverse ++ d) b .star) :
    HasType (ks.reverse ++ e) (renameCtx ks.length g) (.lam m)
      (.arr (a.subst (liftN ks.length σ)) (b.subst (liftN ks.length σ))) := by
  have h' := h.conv (Q001Basis.convSub layout σ)
    (Q001Basis.kindSub (closeKind ks (.arr ka kb)) ws)
  obtain ⟨_, _, ea, eb, opened⟩ := openLambdaSubst ks a b σ h'
  have l : Q109SharedDomain.WellSub (ks.reverse ++ d) (ks.reverse ++ e)
      (liftN ks.length σ) := by
    simpa only [List.length_reverse] using liftWell ks.reverse ws
  exact opened.conv (.arr ea.sym eb.sym)
    (.arr (Q001Basis.kindSub ka l) (Q001Basis.kindSub kb l))

/-- The actual Q109 callback cannot have one shared Curry declaration.

The zero-spine branch is closed by the one-call occurrence in the raw
callback.  The other zero branch is closed by the two leading lambdas of K
after arbitrary constructor substitution.  In the positive branch, the
opened telescope obstruction C139 applies to the two callback gaps. -/
theorem excludeGeneric (kg : HasKind d G .star) (good : Good d (G :: g))
    (typed : HasType d (G :: g) (.lam capturedBody) t)
    (p : HasType dp gp Term.kestrel (G.subst σp))
    (wp : Q109SharedDomain.WellSub d dp σp) (gpok : Good dp gp)
    (l : HasType dl gl (.lam (.app (.var 0) u)) (G.subst σl))
    (wl : Q109SharedDomain.WellSub d dl σl) (glok : Good dl gl) : False := by
  rcases hasKindTelescopeOrZeroSpine kg with
    ⟨ks, a, b, layout, ka, kb⟩ | ⟨nf, norm, cv, hz⟩
  · have bt := subjectReduction typed good (Q013.Beta.lam exposeGaps)
    exact Q109TelescopeObstruction.excludeOpened bt
      (.binder twoGaps.1) (.binder twoGaps.2) rfl ks layout ka kb
      (openAt p wp layout ka kb) (openAt l wl layout ka kb)
      (telescopeGood ks gpok) (telescopeGood ks glok)
  · obtain ⟨s, head⟩ := partition
      (left := fun _ => True) (right := fun _ => False) kg
      (fun _ _ _ => .inl trivial)
    rcases head with h | h
    · have z := h.normalCount norm cv
      have z' : s = 0 := z.symm.trans hz
      rw [z'] at h
      exact oneCallNotZeroSpine typed
        (.binder (.here (.arg .start))) rfl h
    · have z := h.normalCount norm cv
      have z' : s = 0 := z.symm.trans hz
      rw [z'] at h
      have sp : Spine true (fun _ => False) (G.subst σp) 0 :=
        h.sub (fun _ bad => False.elim bad)
      have bad := zeroLambdaSpineBound sp p
      contradiction

end Problem5.Work.Q109TelescopeViewsDecision
