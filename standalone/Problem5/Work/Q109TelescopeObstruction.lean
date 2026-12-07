import Problem5.Work.Q109EndpointBounds

namespace Problem5.Work.Q109TelescopeObstruction

open Omega Q103JointFamily Q109GapSpines Q109EndpointBounds
open Q026Telescope (telescope liftN)

private def outside : Nat → Nat → Prop
  | 0 => fun _ => True
  | n+1 => extend false (outside n)

private theorem outsideIff (n i : Nat) : outside n i ↔ n ≤ i := by
  induction n generalizing i with
  | zero => simp [outside]
  | succ n ih => cases i with
    | zero => simp [outside,extend]
    | succ i => simpa only [outside,extend,Nat.succ_le_succ_iff] using ih i

private theorem localFixed {i : Nat} (h : i < n) (σ : Nat → Ty) : liftN n σ i = .var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [liftN,ih (Nat.lt_of_succ_lt_succ h),Ty.rename]

private theorem keepLocal (σ : Nat → Ty) (i : Nat) (h : i<n) :
    Head (fun _ => True) (liftN n σ i) := (localFixed h σ) ▸ Head.var trivial

private theorem pack (ks : List Kind) (offset : Nat)
    (left : Bound true inp (outside (ks.length+offset)) a s)
    (right : Bound false out (outside (ks.length+offset)) b t) :
    Frames inp out s t (outside offset) (telescope ks (.arr a b)) := by
  induction ks generalizing offset with
  | nil => exact .arr (by simpa using left) (by simpa using right)
  | cons k ks ih =>
    apply Frames.all
    apply ih (offset+1)
    · simpa [Nat.succ_add,Nat.add_assoc] using left
    · simpa [Nat.succ_add,Nat.add_assoc] using right

/-- No declaration with any genuine telescope of universal binders and an
    arrow body can type both unequal gaps generically and then supply a projection and
    peel under independent substitutions of its ambient kind variables.
    No restriction is imposed on the callback's seed or result type. -/
theorem excludeOpenedSeed
    (typed : HasType d ctx m z) (zeroGap : Gap i 0 m) (oneGap : Gap i 1 m)
    (hit : ctx[i]? = some decl) (ks : List Kind) (layout : Conv decl (telescope ks (.arr a b)))
    (ka : HasKind (ks.reverse ++ d) a .star) (kb : HasKind (ks.reverse ++ d) b .star)
    (shape : Q104RigidReserve.SeedShape 0 0 extra seedBody)
    (push : HasType dp gp (.lam seedBody)
      (.arr (a.subst (liftN ks.length σp)) (b.subst (liftN ks.length σp))))
    (peel : HasType dl gl (.lam (.app (.var 0) u))
      (.arr (a.subst (liftN ks.length σl)) (b.subst (liftN ks.length σl))))
    (goodP : Q015Reduction.Good dp gp) (goodL : Q015Reduction.Good dl gl) : False := by
  let localIndex (j : Nat) := j < ks.length
  let ambient := outside ks.length
  have split (i : Nat) : localIndex i ∨ ambient i :=
    (Nat.lt_or_ge i ks.length).imp id ((outsideIff _ _).2)
  obtain ⟨s,src⟩ := partition (left := localIndex) (right := ambient) ka (fun j _ _ => split j)
  obtain ⟨t,dst⟩ := partition (left := ambient) (right := localIndex) kb (fun j _ _ => (split j).symm)
  have arrange {inp out} (lo : Bound true inp ambient a s) (hi : Bound false out ambient b t) :
      Frames inp out s t (outside 0) decl :=
    .conv (pack ks 0 lo hi) layout.sym
  have atZero {inp out} (lo : Bound true inp ambient a s) (hi : Bound false out ambient b t) :=
    gapBounds typed zeroGap hit (arrange lo hi)
  have kP : HasKind dp (b.subst (liftN ks.length σp)) .star := by
    cases Q012.resultKind push with | arr _ k => exact k
  have kL : HasKind dl (b.subst (liftN ks.length σl)) .star := by
    cases Q012.resultKind peel with | arr _ k => exact k
  -- The projection preserves the lower bound, including when it is identity.
  have forward (lower : Prefix s a) (tail : Spine true localIndex b t) : s ≤ t := by
    have le := compareBounds (seedMinimum push goodP shape (lower.sub _)) (tail.sub (keepLocal σp)) kP
    omega
  -- Peel consumes precisely one arrow from a locally rigid input at fresh indices.
  have backward (rigid : Spine false localIndex a s) (lower : Prefix t b) : t+1 ≤ s := by
    obtain ⟨v,e,h⟩ := peelHeight peel goodL (rigid.sub (keepLocal σl))
    have le := compareBounds (lower.sub _) h kL
    omega
  rcases src with src | src <;> rcases dst with dst | dst
  · have le := (atZero (.lower (prefixOf src)) (.known dst)).2 rfl
    have lt := backward src (prefixOf dst)
    omega
  · have pos := forward (prefixOf src) dst
    have neg := backward src (prefixOf dst)
    omega
  · have bounds := atZero (.known src) (.known dst)
    have next := gapBounds typed oneGap hit (arrange (.known src) (.known dst))
    have lo := bounds.2 rfl
    have hi := next.1 rfl
    omega
  · have next := gapBounds typed oneGap hit (arrange (.known src) (.lower (prefixOf dst)))
    have strict := next.1 rfl
    have le := forward (prefixOf src) dst
    omega

/-- No declaration with any genuine telescope of universal binders and an
    arrow body can type both unequal gaps generically and then supply K and
    peel under independent substitutions of its ambient kind variables.
    No restriction is imposed on the callback's seed or result type. -/
theorem excludeOpened
    (typed : HasType d ctx m z) (zeroGap : Gap i 0 m) (oneGap : Gap i 1 m)
    (hit : ctx[i]? = some decl) (ks : List Kind) (layout : Conv decl (telescope ks (.arr a b)))
    (ka : HasKind (ks.reverse ++ d) a .star) (kb : HasKind (ks.reverse ++ d) b .star)
    (push : HasType dp gp Term.kestrel
      (.arr (a.subst (liftN ks.length σp)) (b.subst (liftN ks.length σp))))
    (peel : HasType dl gl (.lam (.app (.var 0) u))
      (.arr (a.subst (liftN ks.length σl)) (b.subst (liftN ks.length σl))))
    (goodP : Q015Reduction.Good dp gp) (goodL : Q015Reduction.Good dl gl) : False :=
  excludeOpenedSeed typed zeroGap oneGap hit ks layout ka kb (.binder (.seed .start)) push peel goodP goodL

end Problem5.Work.Q109TelescopeObstruction
