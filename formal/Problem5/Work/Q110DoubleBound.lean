import Problem5.Work.Q110Double

namespace Problem5.Work.Q110DoubleBound
open Q110Double
open Omega Q015Reduction Q109SharedDomain Q109EndpointBounds Q103JointFamily
open Q006Confluence (arrInjective arrNotAll allNotArr allBinderKind)
open Q026Telescope (telescope liftN prefixSub)
open Q109GapSpines (Gap)
open Q109TelescopeViews

local macro "prior%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private theorem expose (ks : List Kind) (o : Origin f Y e t)
    (layout : Conv t (telescope ks (.arr a b))) :
    ∃ τ, WellSub f (ks.reverse ++ e) τ ∧ Conv a (Y.subst τ) := by
  obtain ⟨v,cv,h⟩ := o
  have eq := cv.sym.trans layout
  clear cv layout
  induction ks generalizing e v with
  | nil =>
    cases h with
    | arrow w eq' => exact ⟨_,w,(arrInjective eq).1.sym.trans eq'.sym⟩
    | all => exact (allNotArr eq).elim
  | cons k ks ih =>
    cases h with
    | arrow => exact (arrNotAll eq).elim
    | all rest =>
      obtain ⟨same,c⟩ := allBinderKind eq
      cases same
      simpa [List.reverse_cons,List.append_assoc] using ih _ rest c

private inductive Cross : Nat → Nat → Term → Prop where
  | hit : Cross i j (.app (.var i) (.app (.var j) u))
  | lam : Cross (i+1) (j+1) m → Cross i j (.lam m)
  | arg : Cross i j u → Cross i j (.app f u)

private theorem incompatible (h : HasType d g m w) (site : Cross i j m)
    (loc : g[i]? = some G) (other : g[j]? = some Y)
    (fn : Frames false false s 0 ambient G) (y : Spine false fixed Y s) : False := by
  induction h generalizing i j G Y ambient fixed with
  | var => cases site
  | lam _ _ ih =>
    cases site with
    | lam inner => exact ih inner loc other fn y
  | app hf hu _ ih =>
    cases site with
    | arg inner => exact ih inner loc other fn y
    | hit =>
      have v := (prior% Q109EndpointBounds variableAt) hf rfl loc fn
      have endpoints := (prior% Q109EndpointBounds Frames.endpoints) v .refl
      have lo := (prior% Q109EndpointBounds Bound.minimum) endpoints.1
      obtain ⟨r,len,hi⟩ := callBound hu (.arg .start) other y
      have le := compareBounds lo hi (Q012.resultKind hu)
      omega
  | gen _ ih =>
    exact ih site (by simp [loc]) (by simp [other]) ((prior% Q109EndpointBounds Frames.lift) fn) y.lift
  | inst _ _ ih | conv _ _ _ ih => exact ih site loc other fn y

private abbrev outside := prior% Q109TelescopeObstruction outside

/-- If A ends at an outer quantified variable, its specialization is still
rigid at the opened binder. Then g (y z) requires s arrows after spending one. -/
private theorem rigid (layout : Conv G (telescope ks (.arr a b)))
    (loc : h[0]? = some (G.subst ρ)) (typed : HasType f (Y :: h) body z)
    (o : Origin f Y dl (G.subst σl))
    (src : Spine false (fun i => i < ks.length) a s) : False := by
  have cv := Q001Basis.convSub layout σl
  rw [prefixSub,Ty.subst] at cv
  obtain ⟨τ,well,eq⟩ := expose ks o cv
  have hi : Spine false (fun _ => True) (Y.subst τ) s :=
    .conv (src.sub ((prior% Q109TelescopeObstruction keepLocal) σl)) eq
  have call := Q001Basis.convSub (Q001Basis.convSub layout ρ) τ
  rw [prefixSub,prefixSub,Ty.subst,Ty.subst] at call
  have low : Frames false false s 0 (outside 0) ((G.subst ρ).subst τ) :=
    .conv ((prior% Q109TelescopeObstruction pack) ks 0
      (.lower (((prefixOf src).sub _).sub _)) (.lower .zero)) call.sym
  exact incompatible (Q001Basis.typeSub typed well) (i := 1) (j := 0)
    (.arg (.lam (.arg .hit))) (by simp [loc]) rfl low hi

private theorem gaps : Gap 0 0 (.lam body) ∧ Gap 0 1 (.lam body) :=
  ⟨.binder (.arg (.binder (.use .call))),.binder (.use (.binder .call))⟩

private theorem excludeArrow (typed : HasType d (G::g) (.lam body) t)
    (layout : Conv G (telescope ks (.arr a b)))
    (ka : HasKind (ks.reverse++d) a .star) (kb : HasKind (ks.reverse++d) b .star)
    (loc : h[0]? = some (G.subst ρ)) (inner : HasType f (Y::h) body z)
    (o : Origin f Y dl (G.subst σl))
    (p : HasType dp gp Term.identity (G.subst σp)) (wp : WellSub d dp σp) (good : Good dp gp) :
    False := by
  let localIndex (j : Nat) := j < ks.length
  let ambient := outside ks.length
  have split (i : Nat) : localIndex i ∨ ambient i :=
    (Nat.lt_or_ge i ks.length).imp id (((prior% Q109TelescopeObstruction outsideIff) _ _).2)
  obtain ⟨s,src⟩ := partition (left := localIndex) (right := ambient) ka (fun j _ _ => split j)
  obtain ⟨r,dst⟩ := partition (left := ambient) (right := localIndex) kb (fun j _ _ => (split j).symm)
  rcases src with src | src
  · exact rigid layout loc inner o src
  have arrange {out} (hi : Bound false out ambient b r) :
      Frames true out s r (outside 0) G :=
    .conv ((prior% Q109TelescopeObstruction pack) ks 0 (.known src) hi) layout.sym
  rcases dst with dst | dst
  · have lo := (gapBounds typed gaps.1 rfl (arrange (.known dst))).2 rfl
    have hi := (gapBounds typed gaps.2 rfl (arrange (.known dst))).1 rfl
    omega
  · have hi := (gapBounds typed gaps.2 rfl (arrange (.lower (prefixOf dst)))).1 rfl
    have idTy := (prior% Q109Separation openAt) p wp layout ka kb
    have k : HasKind (ks.reverse++dp) (b.subst (liftN ks.length σp)) .star := by
      cases Q012.resultKind idTy with | arr _ k => exact k
    have lo := compareBounds
      (seedMinimum idTy (telescopeGood ks good) (.seed .start) ((prefixOf src).sub _))
      (dst.sub ((prior% Q109TelescopeObstruction keepLocal) σp)) k
    omega

theorem noOmega : ¬ Omega.Typable witness := by
  rintro ⟨e,ctx,t,wf,ht⟩
  have good : Good e ctx := fun _ a loc => wf a (List.mem_of_getElem? loc)
  obtain ⟨d,G,g,_,f,Y,h,_,ρ,dp,gp,σp,dl,σl,kg,hb,_,hit,hz,ok,wp,p,_,o⟩ := link ht good
  rcases hasKindTelescopeOrZeroSpine kg with ⟨ks,a,b,layout,ka,kb⟩ | ⟨nf,norm,cv,zero⟩
  · exact excludeArrow hb layout ka kb hit hz o p wp ok
  · obtain ⟨s,head⟩ := partition (left := fun _ => True) (right := fun _ => False) kg
      (fun _ _ _ => .inl trivial)
    rcases head with hv | hv
    · have eq : s = 0 := (hv.normalCount norm cv).symm.trans zero
      rw [eq] at hv
      exact oneCallNotZeroSpine hb ((prior% Q109Separation containsCall) gaps.1) rfl hv
    · have eq : s = 0 := (hv.normalCount norm cv).symm.trans zero
      rw [eq] at hv
      have sp : Spine true (fun _ => False) (G.subst σp) 0 := hv.sub (fun _ bad => False.elim bad)
      have bad := zeroLambdaSpineBound sp p
      simp [Term.identity,Q020Spine.leadingLambdas] at bad

theorem separatorAt20 :
    ∃ m, Q001Basis.InScope 0 m ∧ Q039LinearExpansion.nodes m = 20 ∧
      Positive.Typable m ∧ ¬ Omega.Typable m :=
  ⟨witness,closed,size,⟨[],_,by simp,positive⟩,noOmega⟩

end Problem5.Work.Q110DoubleBound
