import Problem5.Work.Q109CallbackOrigin
import Problem5.Work.Q109SharedDomain
import Problem5.Work.Q109Witness
import Problem5.Work.Q109TelescopeViews
import Problem5.Work.Q109TelescopeObstruction
import Problem5.Omega
import Problem5.Work.Q001Basis
import Problem5.Work.Q013
import Problem5.Work.Q015Reduction
import Problem5.Work.Q020Spine
import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q026Telescope
import Problem5.Work.Q103JointFamily
import Problem5.Work.Q104RigidReserve
import Problem5.Work.Q104SeedSubterms
import Problem5.Work.Q109GapSpines
import Problem5.Work.Q109UnequalGaps
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q109Separation
open Omega
open Q015Reduction (Good)
private theorem actual (source : Q109SharedDomain.Origin d a e t) (ka : HasKind d a .star)
    (call : Q109CallbackOrigin.CallOrigin e t m) :
    ∃ d' g' σ, Good d' g' ∧ Q109SharedDomain.WellSub d d' σ ∧
      HasType d' g' m (a.subst σ) := by
  obtain ⟨d',g',decl,input,output,good,_,⟨τ,well,elim⟩,ordered,arg⟩ := call
  obtain ⟨σ,hs,eq⟩ := Q109SharedDomain.domainAt source well elim ordered
  exact ⟨d',g',σ,good,hs,.conv arg eq (Q001Basis.kindSub ka hs)⟩
/-- An unrestricted typing of the held redex would use one generic parameter
declaration for g, with independent well-kinded instances at K and the literal peel. -/
private theorem shared (typed : Omega.Typable Q109UnequalGaps.held) :
    ∃ d a g b, HasKind d a .star ∧ Good d (a::g) ∧
      HasType d (a::g) (.lam Q109UnequalGaps.capturedBody) b ∧
      (∃ dp gp σ, Good dp gp ∧ Q109SharedDomain.WellSub d dp σ ∧
        HasType dp gp Term.kestrel (a.subst σ)) ∧
      (∃ dl gl σ, Good dl gl ∧ Q109SharedDomain.WellSub d dl σ ∧
        HasType dl gl (.lam (.app (.var 0) (.var 3))) (a.subst σ)) := by
  obtain ⟨e,ctx,t,good,cb,peel,push⟩ := Q109CallbackOrigin.heldTypableOrigin typed
  obtain ⟨d,a,g,b,ka,ga,hb,origin⟩ := Q109SharedDomain.generic cb good
  exact ⟨d,a,g,b,ka,ga,hb,actual origin ka push,actual origin ka peel⟩
open Q109UnequalGaps Q026Telescope Q109TelescopeViews Q103JointFamily Q015Reduction
private theorem liftWell (p : List Kind) (w : Q109SharedDomain.WellSub d e σ) :
    Q109SharedDomain.WellSub (p++d) (p++e) (liftN p.length σ) := by
  induction p with
  | nil => exact w
  | cons k p ih =>
    intro i j h
    cases i with
    | zero => exact .var h
    | succ i => exact Q001Basis.kindRen (ih i j h) (fun _ _ e => e)
private theorem closeKind (ks : List Kind) (hb : HasKind (ks.reverse++d) t .star) :
    HasKind d (telescope ks t) .star := by
  induction ks generalizing d with
  | nil => exact hb
  | cons k ks ih => exact .all (ih (by simpa [List.reverse_cons,List.append_assoc] using hb))
private theorem openAt
    (h : HasType e g (.lam m) (G.subst σ)) (ws : Q109SharedDomain.WellSub d e σ)
    (layout : Conv G (telescope ks (.arr a b)))
    (ka : HasKind (ks.reverse++d) a .star) (kb : HasKind (ks.reverse++d) b .star) :
    HasType (ks.reverse++e) (renameCtx ks.length g) (.lam m)
      (.arr (a.subst (liftN ks.length σ)) (b.subst (liftN ks.length σ))) := by
  have h' := h.conv (Q001Basis.convSub layout σ) (Q001Basis.kindSub (closeKind ks (.arr ka kb)) ws)
  obtain ⟨_,_,ea,eb,opened⟩ := openLambdaSubst ks a b σ h'
  have l : Q109SharedDomain.WellSub (ks.reverse++d) (ks.reverse++e) (liftN ks.length σ) := by
    simpa only [List.length_reverse] using liftWell ks.reverse ws
  exact opened.conv (.arr ea.sym eb.sym) (.arr (Q001Basis.kindSub ka l) (Q001Basis.kindSub kb l))
private theorem containsCall (gap : Q109GapSpines.Gap i n m) : Q104SeedSubterms.Contains i 1 m := by
  induction gap with
  | use _ => exact .here (.arg .start)
  | binder _ ih => exact .binder ih
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
/-- A variable called across two unequal gaps cannot also accept a projection and a peel
under two independent substitutions of its generic declaration. -/
theorem excludeGapsSeed (kg : HasKind d G .star)
    (typed : HasType d ctx m t) (loc : ctx[i]? = some G)
    (zeroGap : Q109GapSpines.Gap i 0 m) (oneGap : Q109GapSpines.Gap i 1 m)
    (shape : Q104RigidReserve.SeedShape 0 0 extra seedBody)
    (p : HasType dp gp (.lam seedBody) (G.subst σp)) (wp : Q109SharedDomain.WellSub d dp σp) (gpok : Good dp gp)
    (l : HasType dl gl (.lam (.app (.var 0) u)) (G.subst σl)) (wl : Q109SharedDomain.WellSub d dl σl) (glok : Good dl gl) : False := by
  rcases hasKindTelescopeOrZeroSpine kg with ⟨ks,a,b,layout,ka,kb⟩ | ⟨nf,norm,cv,hz⟩
  · exact Q109TelescopeObstruction.excludeOpenedSeed typed zeroGap oneGap loc ks layout ka kb shape
      (openAt p wp layout ka kb) (openAt l wl layout ka kb) (telescopeGood ks gpok) (telescopeGood ks glok)
  · obtain ⟨s,head⟩ := partition (left := fun _ => True) (right := fun _ => False) kg (fun _ _ _ => .inl trivial)
    rcases head with h | h
    · have z := h.normalCount norm cv
      have z' : s=0 := z.symm.trans hz
      rw [z'] at h
      exact oneCallNotZeroSpine typed (containsCall zeroGap) loc h
    · have z := h.normalCount norm cv
      have z' : s=0 := z.symm.trans hz
      rw [z'] at h
      have sp : Spine true (fun _ => False) (G.subst σp) 0 := h.sub (fun _ bad => False.elim bad)
      have bad := zeroLambdaSpineBound sp p
      simp [Q020Spine.leadingLambdas] at bad
/-- A variable called across two unequal gaps cannot also accept K and a peel
under two independent substitutions of its generic declaration. -/
theorem excludeGaps (kg : HasKind d G .star)
    (typed : HasType d ctx m t) (loc : ctx[i]? = some G)
    (zeroGap : Q109GapSpines.Gap i 0 m) (oneGap : Q109GapSpines.Gap i 1 m)
    (p : HasType dp gp Term.kestrel (G.subst σp)) (wp : Q109SharedDomain.WellSub d dp σp) (gpok : Good dp gp)
    (l : HasType dl gl (.lam (.app (.var 0) u)) (G.subst σl)) (wl : Q109SharedDomain.WellSub d dl σl) (glok : Good dl gl) : False :=
  excludeGapsSeed kg typed loc zeroGap oneGap (.binder (.seed .start)) p wp gpok l wl glok
/-- Even the intermediate closed term retaining the captured K has no Fω typing. -/
theorem heldUntypable : ¬ Omega.Typable Q109UnequalGaps.held := by
  intro assumed
  obtain ⟨d,a,g,b,ka,ga,hb,⟨_,_,_,gp,wp,p⟩,⟨_,_,_,gl,wl,l⟩⟩ := shared assumed
  have gaps := subjectReduction hb ga (Q013.Beta.lam exposeGaps)
  exact excludeGaps ka gaps rfl (.binder twoGaps.1) (.binder twoGaps.2) p wp gp l wl gl
end Problem5.Work.Q109Separation
