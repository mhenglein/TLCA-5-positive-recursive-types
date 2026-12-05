import Problem5.Work.Q024OrderedInstances
import Problem5.Work.Q017IdentityTypes
import Problem5.Work.Q014Translation
import Problem5.Work.IdentitySpectrum

namespace Problem5.Work.Q026Telescope

open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q017IdentityTypes
open Problem5.Work.Q024OrderedInstances

/-!
This module isolates the rigid-head branch and the finite telescope-arrow
branch of the matching question.  The remaining full criterion must still
classify terminal flexible and bound heads after the telescope is stripped.
-/

/-- A constructor-only elimination path cannot instantiate a rigid input. -/
theorem rigidElim {d : List Kind} {u v : Ty}
    (h : Elim d u v) (rigid : NoUniversal u) : Conv u v := by
  induction h with
  | base => exact .refl
  | conv _ eq _ ih => exact ih.trans eq
  | inst _ _ ih => exact False.elim (rigid _ _ ih)

/-- At a rigid input, the finite matching certificate has length zero. -/
theorem rigidMatch {d : List Kind} {u a b : Ty}
    (hu : HasKind d u .star) (rigid : NoUniversal u)
    (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasType d [] Term.identity (.arr u (.arr a b)) ↔
      Conv u (.arr a b) := by
  rw [literalArrowElim hu]
  constructor
  · intro h
    exact rigidElim h rigid
  · intro h
    exact .conv .base h (by exact .arr ha hb)

private theorem selectorNeutralKind (_b : Ty) :
    HasKind (.star :: .star :: (.arr .star .star) :: d)
      (.app (.var 2) (.var 1)) .star :=
  .app (.var rfl) (.var rfl)

private theorem selectorNeutralNormal (_b : Ty) :
    Q020Spine.BetaNormal (.app (.var 2) (.var 1)) :=
  .app .var .var (by intro k t h; cases h)

private theorem selectorNeutralRigid (b : Ty) :
    NoUniversal (.app (.var 2) (.var 1)) := by
  intro k t eq
  obtain ⟨_, bad, _⟩ :=
    Q020Spine.normalAllView (selectorNeutralNormal b) eq
  cases bad

/-- The Q014 selector interface has no identity typing at any index. -/
theorem selectorInterfaceRejectsIdentity (b : Ty) :
    ¬HasType d [] Term.identity (Q014Translation.selectorTy b) := by
  intro h
  have opened := IdentitySpectrum.freshUniversal
    (IdentitySpectrum.freshUniversal
      (IdentitySpectrum.freshUniversal h))
  have hu := selectorNeutralKind (d := d) b
  have rigid := selectorNeutralRigid b
  have e := (literalArrowElim hu).mp opened
  have exact := rigidElim e rigid
  obtain ⟨_, _, bad, _⟩ :=
    Q020Spine.normalArrView (selectorNeutralNormal b) exact
  cases bad

/-! Genuine dependent telescopes are formed without shifting their body.
Shifts appear only when a selected outer argument is substituted under the
remaining binders. -/

/-- A telescope of outer universal binders, with no formation-time shifts. -/
def telescope (ks : List Kind) (t : Ty) : Ty := ks.foldr Ty.all t

/-- Iterate constructor substitution lifting under a telescope of binders. -/
def liftN : Nat → (Nat → Ty) → Nat → Ty
  | 0, s => s
  | n + 1, s => liftN n (liftSub s)

def instantiateSub (arg : Ty) : Nat → Ty
  | 0 => arg
  | i + 1 => .var i

private theorem outerUnshift (t arg : Ty) :
    (t.rename Nat.succ).subst (instantiateSub arg) = t := by
  simp [instantiateSub, tySR, tyIdentity]

/-- Substitute while leaving `ks` residual binders open. -/
def substUnder (ks : List Kind) (s : Nat → Ty) (t : Ty) : Ty :=
  t.subst (liftN ks.length s)

/-- The shared finite matching certificate for a dependent telescope. -/
def Match (d : List Kind) : List Kind → Ty → Ty → Ty → Ty → Prop
  | [], a, b, c, e => Conv a c ∧ Conv b e
  | k :: ks, a, b, c, e =>
      ∃ x, HasKind d x k ∧
        Match d ks
          (substUnder ks (instantiateSub x) a)
          (substUnder ks (instantiateSub x) b) c e

theorem prefixSub (ks : List Kind) (t : Ty) (s : Nat → Ty) :
    (telescope ks t).subst s = telescope ks (t.subst (liftN ks.length s)) := by
  induction ks generalizing t s with
  | nil => rfl
  | cons k ks ih =>
      simp only [telescope, List.foldr, Ty.subst]
      congr 1
      change Ty.subst (liftSub s) (telescope ks t) =
        telescope ks (t.subst (liftN ks.length (liftSub s)))
      rw [ih (t := t) (s := liftSub s)]

private theorem kindInstantiateAny {d : List Kind} {k j : Kind}
    {body arg : Ty} (hb : HasKind (k :: d) body j)
    (ha : HasKind d arg k) :
    HasKind d (instantiate body arg) j := by
  apply Q001Basis.kindSub hb (d' := d) (s := instantiateSub arg)
  intro i l entry
  cases i with
  | zero =>
      have eq : k = l := by simpa using entry
      cases eq
      exact ha
  | succ i => exact .var (by simpa using entry)

private theorem elimAppend {d : List Kind} {u v w : Ty}
    (h₁ : Elim d u v) (h₂ : Elim d v w) : Elim d u w := by
  induction h₂ generalizing u with
  | base => exact h₁
  | conv _ eq hw ih => exact .conv (ih h₁) eq hw
  | inst _ ha ih => exact .inst (ih h₁) ha

/-! A first-instantiation view.  It separates conversion-only paths from the
first genuine instantiation while retaining the kind of a conversion endpoint.
-/
private theorem exposeInst {d : List Kind} {u v : Ty}
    (hu : HasKind d u .star) : Elim d u v →
    (Conv u v ∧ HasKind d v .star) ∨
      ∃ k body arg,
        Conv u (.all k body) ∧ HasKind d (.all k body) .star ∧
          HasKind d arg k ∧
          Elim d (instantiate body arg) v
  | .base => .inl ⟨.refl, hu⟩
  | .conv h eq hw =>
      match exposeInst hu h with
      | .inl ⟨hconv, _hkind⟩ => .inl ⟨hconv.trans eq, hw⟩
      | .inr ⟨k, body, arg, hstart, hbody, harg, rest⟩ =>
          .inr ⟨k, body, arg, hstart, hbody, harg,
            elimAppend rest (.conv .base eq hw)⟩
  | .inst h harg =>
      match exposeInst hu h with
      | .inl ⟨hconv, hkind⟩ => .inr ⟨_, _, _, hconv, hkind, harg, .base⟩
      | .inr ⟨k, body, arg, hstart, hbody, harg₀, rest⟩ =>
          .inr ⟨k, body, arg, hstart, hbody, harg₀,
            elimAppend rest (.inst .base harg)⟩

private theorem prefixSpecializeKind {d : List Kind} {k : Kind}
    (ks : List Kind) (t x : Ty)
    (ht : HasKind (k :: d) (telescope ks t) .star)
    (hx : HasKind d x k) :
    HasKind d (telescope ks (t.subst (liftN ks.length (instantiateSub x)))) .star := by
  have h := Q001Basis.kindSub ht (d' := d) (s := instantiateSub x) (by
    intro i j entry
    cases i with
    | zero =>
        have eq : k = j := by simpa using entry
        cases eq
        exact hx
    | succ i => exact .var (by simpa using entry))
  rw [prefixSub] at h
  exact h

private theorem matchConvLeft {d : List Kind} {ks : List Kind}
    {a b a' b' c e : Ty} (ha : Conv a a') (hb : Conv b b') :
    Match d ks a' b' c e → Match d ks a b c e := by
  induction ks generalizing a b a' b' with
  | nil =>
      intro h
      exact ⟨ha.trans h.1, hb.trans h.2⟩
  | cons k ks ih =>
      intro h
      rcases h with ⟨x, hx, rest⟩
      refine ⟨x, hx, ih ?_ ?_ rest⟩
      · exact Q001Basis.convSub ha (liftN ks.length (instantiateSub x))
      · exact Q001Basis.convSub hb (liftN ks.length (instantiateSub x))

private theorem elimToMatch {d : List Kind} {ks : List Kind}
    {a b c e : Ty}
    (h : Elim d (telescope ks (.arr a b)) (.arr c e))
    (hs : HasKind d (telescope ks (.arr a b)) .star) :
    Match d ks a b c e := by
  induction ks generalizing a b with
  | nil =>
      exact arrInjective (rigidElim h (arrowNoUniversal a b))
  | cons k ks ih =>
      have view := exposeInst hs h
      cases view with
      | inl hconv =>
          have first := hconv.1
          change Conv (.all k (telescope ks (.arr a b))) (.arr c e) at first
          exact False.elim (allNotArr first)
      | inr hview =>
          obtain ⟨k', body', x, hstart, hbody, hx, rest⟩ := hview
          have binders := allBinderKind hstart
          have same : k = k' := binders.1
          cases same
          have bodyConv : Conv (telescope ks (.arr a b)) body' := binders.2
          let a' := substUnder ks (instantiateSub x) a
          let b' := substUnder ks (instantiateSub x) b
          have startRest : Conv (telescope ks (.arr a' b'))
              (instantiate body' x) := by
            have transported := Q001Basis.convSub bodyConv (instantiateSub x)
            rw [prefixSub] at transported
            change Conv (telescope ks (.arr a' b')) (instantiate body' x) at transported
            exact transported
          have bodyKind : HasKind (k :: d) body' .star := by
            cases hbody with
            | all hb => exact hb
          have instKind : HasKind d (instantiate body' x) .star :=
            kindInstantiateAny bodyKind hx
          have residual : Elim d (telescope ks (.arr a' b')) (.arr c e) := by
            exact elimAppend (.conv .base startRest instKind) rest
          have innerKind : HasKind (k :: d) (telescope ks (.arr a b)) .star := by
            cases hs with
            | all hb => exact hb
          have residualKind : HasKind d (telescope ks (.arr a' b')) .star := by
            simpa [a', b', substUnder, Ty.subst] using
              prefixSpecializeKind ks (.arr a b) x innerKind hx
          exact ⟨x, hx, ih residual residualKind⟩

private theorem matchToElim {d : List Kind} {ks : List Kind}
    {a b c e : Ty}
    (hs : HasKind d (telescope ks (.arr a b)) .star)
    (hc : HasKind d c .star) (he : HasKind d e .star) :
    Match d ks a b c e → Elim d (telescope ks (.arr a b)) (.arr c e) := by
  induction ks generalizing a b with
  | nil =>
      intro h
      exact .conv .base (.arr h.1 h.2) (.arr hc he)
  | cons k ks ih =>
      intro h
      rcases h with ⟨x, hx, rest⟩
      let a' := substUnder ks (instantiateSub x) a
      let b' := substUnder ks (instantiateSub x) b
      have innerKind : HasKind (k :: d) (telescope ks (.arr a b)) .star := by
        cases hs with
        | all hb => exact hb
      have residualKind : HasKind d (telescope ks (.arr a' b')) .star := by
        simpa [a', b', substUnder, Ty.subst] using
          prefixSpecializeKind ks (.arr a b) x innerKind hx
      have residual := ih residualKind rest
      have openEq : Conv (instantiate (telescope ks (.arr a b)) x)
          (telescope ks (.arr a' b')) := by
        have eq : instantiate (telescope ks (.arr a b)) x =
            telescope ks (.arr a' b') := by
          change (telescope ks (.arr a b)).subst (instantiateSub x) = _
          rw [prefixSub]
          rfl
        rw [eq]
        exact .refl
      exact elimAppend (.conv (.inst .base hx) openEq residualKind) residual

/-- Arbitrarily many genuine dependent binders reduce to one shared tuple of
kinded endpoint choices and final conversion. -/
theorem manyArrow (d : List Kind) (ks : List Kind) (a b c e : Ty)
    (hs : HasKind d (telescope ks (.arr a b)) .star)
    (hc : HasKind d c .star) (he : HasKind d e .star) :
    HasType d [] Term.identity
        (.arr (telescope ks (.arr a b)) (.arr c e)) ↔
      Match d ks a b c e := by
  rw [literalArrowElim hs]
  constructor
  · intro h
    exact elimToMatch h hs
  · intro h
    exact matchToElim hs hc he h

/-- The genuinely dependent two-binder telescope can choose distinct endpoint
types, unlike the shared-endpoint control below. -/
theorem dependentTwoBinderArrow {d : List Kind} {a b : Ty}
    (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasType d [] Term.identity
      (.arr (telescope [.star, .star] (.arr (.var 1) (.var 0))) (.arr a b)) := by
  have hs : HasKind d (telescope [.star, .star] (.arr (.var 1) (.var 0))) .star := by
    exact .all (.all (.arr (.var rfl) (.var rfl)))
  apply (manyArrow d [.star, .star] (.var 1) (.var 0) a b hs ha hb).2
  refine ⟨a, ha, ⟨b, hb, ?_⟩⟩
  constructor
  · change Conv ((a.rename Nat.succ).subst (instantiateSub b)) a
    rw [outerUnshift]
    exact .refl
  · change Conv b b
    exact .refl

private theorem noAllArrConv :
    ¬Conv Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P) := by
  exact allNotArr

/-- The same dependent two-binder source cannot produce distinct endpoints
when both endpoints are the same bound variable. -/
theorem sharedTwoBinderRejectsDistinct :
    ¬HasType [] [] Term.identity
      (.arr (telescope [.star, .star] (.arr (.var 1) (.var 1)))
        (.arr Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P))) := by
  intro h
  have hs : HasKind [] (telescope [.star, .star] (.arr (.var 1) (.var 1))) .star := by
    exact .all (.all (.arr (.var rfl) (.var rfl)))
  have hm := (manyArrow [] [.star, .star] (.var 1) (.var 1)
    Q019FixedType.P (.arr Q019FixedType.P Q019FixedType.P) hs
    (.all (.arr (.var rfl) (.var rfl)))
    (.arr (.all (.arr (.var rfl) (.var rfl)))
      (.all (.arr (.var rfl) (.var rfl))))).1 h
  rcases hm with ⟨x, hx, ⟨y, hy, final⟩⟩
  have common :
      (Ty.subst (instantiateSub y) (liftSub (instantiateSub x) 1)) = x := by
    change (x.rename Nat.succ).subst (instantiateSub y) = x
    exact outerUnshift x y
  have final' := final
  change
    Conv (Ty.subst (instantiateSub y) (liftSub (instantiateSub x) 1))
        Q019FixedType.P ∧
      Conv (Ty.subst (instantiateSub y) (liftSub (instantiateSub x) 1))
        (.arr Q019FixedType.P Q019FixedType.P) at final'
  rw [common] at final'
  exact noAllArrConv ((Conv.sym final'.1).trans final'.2)

end Problem5.Work.Q026Telescope
