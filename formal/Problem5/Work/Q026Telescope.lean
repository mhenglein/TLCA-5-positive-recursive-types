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
This module isolates the rigid-head case of the finite matching question.
The full telescope problem must still account for a type whose substitutions
can expose another universal binder.  A rigid neutral head has no such escape.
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

/-! The finite witness used below records all genuine outer instantiations.
Conversions may occur before each instantiation.  The ambient context `d` is
fixed throughout, so the witness is a single kinded substitution tuple rather
than a succession of newly chosen contexts. -/

/-- A prescribed telescope of outer universal binders. -/
def allTelescope : List Kind → Ty → Ty
  | [], body => body
  | k :: ks, body => .all k (allTelescope ks (body.rename Nat.succ))

/-- The finite simultaneous matching certificate for a telescope. -/
def OuterInst (d : List Kind) : List Kind → Ty → Ty → Prop
  | [], u, v => Conv u v
  | k :: ks, u, v =>
      ∃ body arg,
        Conv u (.all k body) ∧
        HasKind d (.all k body) .star ∧
        HasKind d arg k ∧
        OuterInst d ks (instantiate body arg) v

private def outerInstSubTy (arg : Ty) : Nat → Ty
  | 0 => arg
  | i + 1 => .var i

private theorem kindInstantiateAny {d : List Kind} {k j : Kind}
    {body arg : Ty} (hb : HasKind (k :: d) body j)
    (ha : HasKind d arg k) :
    HasKind d (instantiate body arg) j := by
  apply Q001Basis.kindSub hb (d' := d) (s := outerInstSubTy arg)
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

/-! A first-instantiation view.  This is the key finite decomposition: an
elimination path is either conversion-only, or begins with conversion to one
universal followed by one kinded argument and a residual path. -/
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

private theorem outerUnshift (t arg : Ty) :
    (t.rename Nat.succ).subst (outerInstSubTy arg) = t := by
  simp [outerInstSubTy, tySR, tyIdentity]

private theorem allTelescopeRename (ks : List Kind) (body : Ty)
    (r : Nat → Nat) :
    (allTelescope ks body).rename r = allTelescope ks (body.rename r) := by
  induction ks generalizing body r with
  | nil => rfl
  | cons k ks ih =>
      simp only [allTelescope, Ty.rename]
      congr 2
      rw [ih (body := body.rename Nat.succ) (r := upRen r)]
      have e : (body.rename Nat.succ).rename (upRen r) =
          (body.rename r).rename Nat.succ := by
        calc
          (body.rename Nat.succ).rename (upRen r) =
              body.rename (fun i => upRen r (Nat.succ i)) :=
            tyRR body Nat.succ (upRen r)
          _ = body.rename (fun i => Nat.succ (r i)) := by
            congr 1
          _ = (body.rename r).rename Nat.succ :=
            (tyRR body r Nat.succ).symm
      rw [e]

private theorem shiftSubOuter (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) =
      (t.subst s).rename Nat.succ := by
  simp only [tyRS, tySR]
  rfl

private theorem telescopeOpen (ks : List Kind) (body arg : Ty) :
    instantiate (allTelescope ks (body.rename Nat.succ)) arg =
      allTelescope ks body := by
  induction ks generalizing body arg with
  | nil =>
      exact outerUnshift body arg
  | cons k ks ih =>
      simp only [allTelescope, instantiate, Ty.subst]
      change Ty.all k
        ((allTelescope ks ((body.rename Nat.succ).rename Nat.succ)).subst
          (liftSub (outerInstSubTy arg))) = _
      rw [← allTelescopeRename ks (body.rename Nat.succ) Nat.succ]
      rw [shiftSubOuter]
      have h := ih (body := body) (arg := arg)
      congr 1
      rw [show (allTelescope ks (body.rename Nat.succ)).subst
          (outerInstSubTy arg) = allTelescope ks body by
        change (allTelescope ks (body.rename Nat.succ)).subst
          (fun | 0 => arg | n + 1 => .var n) = allTelescope ks body
        exact h]
      exact allTelescopeRename ks body Nat.succ

private theorem outerInstToElim {d : List Kind} {ks : List Kind}
    {u v : Ty} (hv : HasKind d v .star) :
    OuterInst d ks u v → Elim d u v := by
  induction ks generalizing u v with
  | nil =>
      intro hconv
      exact .conv .base hconv hv
  | cons k ks ih =>
      intro h
      rcases h with ⟨body, arg, hconv, hbody, harg, rest⟩
      exact elimAppend (.inst (.conv .base hconv hbody) harg)
        (ih hv rest)

private theorem outerInstConvLeft {d : List Kind} {ks : List Kind}
    {u u' v : Ty} (eq : Conv u u') :
    OuterInst d ks u' v → OuterInst d ks u v := by
  induction ks generalizing u u' v with
  | nil =>
      intro h
      exact eq.trans h
  | cons k ks ih =>
      intro h
      rcases h with ⟨body, arg, hstart, hbody, harg, rest⟩
      exact ⟨body, arg, eq.trans hstart, hbody, harg, rest⟩

private theorem elimToOuterInst {d : List Kind} {ks : List Kind}
    {a b c e : Ty}
    (h : Elim d (allTelescope ks (.arr a b)) (.arr c e))
    (hs : HasKind d (allTelescope ks (.arr a b)) .star) :
    OuterInst d ks (allTelescope ks (.arr a b)) (.arr c e) := by
  induction ks with
  | nil =>
      exact rigidElim h (by
        intro k t eq
        exact arrNotAll eq)
  | cons k ks ih =>
      have view := exposeInst hs h
      cases view with
      | inl hconv =>
          have first := hconv.1
          change Conv (.all k (allTelescope ks ((Ty.arr a b).rename Nat.succ)))
            (Ty.arr c e) at first
          exact False.elim (allNotArr first)
      | inr hview =>
          obtain ⟨k', body', arg, hstart, hbody, harg, rest⟩ := hview
          have binders := allBinderKind hstart
          have same : k = k' := binders.1
          cases same
          have hbodyConv :
              Conv (allTelescope ks ((Ty.arr a b).rename Nat.succ)) body' :=
            binders.2
          have hbodyKind : HasKind d (.all k body') .star := hbody
          have hargKind : HasKind d (instantiate body' arg) .star :=
            kindInstantiateAny (by
              cases hbodyKind with
              | all hb => exact hb) harg
          have hstartRest :
              Conv (allTelescope ks (.arr a b)) (instantiate body' arg) := by
            rw [← telescopeOpen ks (.arr a b) arg]
            exact Q001Basis.convSub hbodyConv (outerInstSubTy arg)
          have hrest :
              Elim d (allTelescope ks (.arr a b)) (.arr c e) :=
            elimAppend (.conv .base hstartRest hargKind) rest
          have hsRest : HasKind d (allTelescope ks (.arr a b)) .star := by
            have inner :
                HasKind (k :: d) (allTelescope ks ((Ty.arr a b).rename Nat.succ))
                  .star := by
              cases hs with
              | all hb => exact hb
            have applied := kindInstantiateAny inner harg
            rw [telescopeOpen ks (.arr a b) arg] at applied
            exact applied
          exact ⟨body', arg, hstart, hbodyKind, harg,
            outerInstConvLeft (Conv.sym hstartRest) (ih hrest hsRest)⟩

/-- Arbitrarily many prescribed outer binders reduce to one shared finite
tuple of kinded substitutions when the endpoint is an arrow. -/
theorem manyArrow (d : List Kind) (ks : List Kind) (a b c e : Ty)
    (hs : HasKind d (allTelescope ks (.arr a b)) .star)
    (hc : HasKind d c .star) (he : HasKind d e .star) :
    HasType d [] Term.identity
        (.arr (allTelescope ks (.arr a b)) (.arr c e)) ↔
      OuterInst d ks (allTelescope ks (.arr a b)) (.arr c e) := by
  rw [literalArrowElim hs]
  constructor
  · intro h
    exact elimToOuterInst h hs
  · intro h
    exact outerInstToElim (.arr hc he) h

end Problem5.Work.Q026Telescope
