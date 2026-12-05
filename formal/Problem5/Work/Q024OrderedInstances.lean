import Problem5.Work.Q021Matching

namespace Problem5.Work.Q024OrderedInstances

open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q001Basis (kindRen kindSub convSub)
open Problem5.Work.Q012
open Problem5.Work.Q021Matching

/-! An elimination path starts at the declared variable type. Its conversion
steps are kinded, and its instantiation steps are always performed on the
current outer universal. No generalization occurs in `Elim`. -/

inductive Elim (d : List Kind) (u : Ty) : Ty → Prop where
  | base : Elim d u u
  | conv : Elim d u a → Conv a b → HasKind d b .star → Elim d u b
  | inst : Elim d u (.all k b) → HasKind d a k →
      Elim d u (instantiate b a)

/-! `Ordered` makes the order visible: first an elimination path, or a fresh
universal introduced after an ordered path in the weakened context. The
conversion on the `gen` branch is the final conversion to the requested
target. -/

inductive Ordered : List Kind → Ty → Ty → Prop where
  | elim : Elim d u v → Ordered d u v
  | gen : Ordered (k :: d) (u.rename Nat.succ) b →
      Conv (.all k b) v → HasKind d v .star → Ordered d u v

private theorem shiftSub (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  simp only [tyRS, tySR]
  rfl

private def instSubTy (a : Ty) : Nat → Ty
  | 0 => a
  | i+1 => .var i

private theorem unshift (t a : Ty) :
    (t.rename Nat.succ).subst (instSubTy a) = t := by
  simp [instSubTy, tySR, tyIdentity]

private theorem kindInstantiate (h : HasKind (k :: d) b .star)
    (ha : HasKind d a k) : HasKind d (instantiate b a) .star := by
  apply kindSub h (d' := d) (s := instSubTy a)
  intro i j entry
  cases i with
  | zero =>
    have eq : k = j := by simpa using entry
    cases eq
    exact ha
  | succ i => exact .var (by simpa using entry)

theorem elimSub (h : Elim d u v) (s : Nat → Ty)
    (hs : ∀ i k, d[i]? = some k → HasKind d' (s i) k) :
    Elim d' (u.subst s) (v.subst s) := by
  induction h generalizing d' s with
  | base => exact .base
  | conv h eq hk ih =>
    exact .conv (ih s hs) (convSub eq s) (kindSub hk hs)
  | inst h ha ih =>
    rw [instSub]
    exact .inst (ih s hs) (kindSub ha hs)

theorem orderedSub (h : Ordered d u v) (s : Nat → Ty)
    (hs : ∀ i k, d[i]? = some k → HasKind d' (s i) k) :
    Ordered d' (u.subst s) (v.subst s) := by
  induction h generalizing d' s with
  | elim h => exact .elim (elimSub h s hs)
  | @gen k d u b v h eq hv ih =>
    apply Ordered.gen
    · have inner := ih (d' := k :: d') (s := liftSub s) (hs := by
        intro i j entry
        cases i with
        | zero => exact .var entry
        | succ i => exact kindRen (hs i j entry) (fun _ _ eq => eq))
      rw [shiftSub] at inner
      exact inner
    · exact convSub eq s
    · exact kindSub hv hs

theorem orderedConv (h : Ordered d u a) (eq : Conv a b)
    (hb : HasKind d b .star) : Ordered d u b := by
  cases h with
  | elim h => exact .elim (.conv h eq hb)
  | gen h prev _ => exact .gen h (prev.trans eq) hb

theorem orderedInst (h : Ordered d u (.all k b))
    (ha : HasKind d a k) :
    Ordered d u (instantiate b a) := by
  cases h with
  | elim h => exact .elim (.inst h ha)
  | gen inner eq hv =>
    have binder := allBinderKind eq
    cases binder.1
    have inner' := orderedSub inner
      (instSubTy a)
      (d' := d)
      (hs := by
        intro i j entry
        cases i with
        | zero =>
          cases entry
          exact ha
        | succ i => exact .var (by simpa using entry))
    have cancel : (u.rename Nat.succ).subst (instSubTy a) = u := unshift u a
    rw [cancel] at inner'
    exact orderedConv inner' (convSub binder.2 (instSubTy a)) (kindInstantiate (by
      cases hv with
      | all hb => exact hb) ha)

private theorem elimToType (hu : HasKind d u .star) : Elim d u v →
    HasType d [u] (.var 0) v
  | .base => .var rfl hu
  | .conv h eq hk => .conv (elimToType hu h) eq hk
  | .inst h ha => .inst (elimToType hu h) ha

private theorem orderedToType (hu : HasKind d u .star) :
    Ordered d u v → HasType d [u] (.var 0) v
  | .elim h => elimToType hu h
  | .gen h eq hv =>
    .conv (.gen (orderedToType (kindRen hu (fun _ _ h => h)) h)) eq hv

private theorem orderedOfTypeAux
    (h : HasType d ctx m v) (hm : m = .var 0)
    (entry : ctx[0]? = some u) (hu : HasKind d u .star) :
    Ordered d u v := by
  induction h generalizing u with
  | var found hk =>
    cases hm
    cases Option.some.inj (entry.symm.trans found)
    exact .elim .base
  | lam | app => cases hm
  | gen h ih =>
    exact .gen
      (ih hm (by simp [entry]) (kindRen hu (fun _ _ h => h)))
      .refl (.all (Q012.resultKind h))
  | inst h ha ih => exact orderedInst (ih hm entry hu) ha
  | conv h eq hk ih => exact orderedConv (ih hm entry hu) eq hk

private theorem orderedOfType (hu : HasKind d u .star)
    (h : HasType d [u] (.var 0) v) : Ordered d u v :=
  orderedOfTypeAux h rfl rfl hu

private theorem orderedArrowToElim (h : Ordered d u t) (eq : t = .arr a b) :
    Elim d u (.arr a b) := by
  induction h with
  | elim h => cases eq; exact h
  | gen _ prev _ => cases eq; exact False.elim (allNotArr prev)

theorem literalArrowOrdered (hu : HasKind d u .star) :
    HasType d [] Term.identity (.arr u v) ↔ Ordered d u v := by
  rw [literalArrow hu]
  constructor
  · exact orderedOfType hu
  · exact orderedToType hu

theorem literalArrowElim (hu : HasKind d u .star) :
    HasType d [] Term.identity (.arr u (.arr a b)) ↔
      Elim d u (.arr a b) := by
  rw [literalArrowOrdered hu]
  constructor
  · intro h
    exact orderedArrowToElim h rfl
  · exact fun h => .elim h

/-! Small checked controls for the two operations that define the order. -/

theorem freshVacuousGeneralization (hu : HasKind d u .star) :
    Ordered d u (.all .star (u.rename Nat.succ)) := by
  apply Ordered.gen
  · exact .elim .base
  · exact .refl
  · exact .all (kindRen hu (fun _ _ h => h))

def higherKindCtor : Ty := .abs .star (.var 0)

def higherKindScheme : Ty :=
  .all (.arr .star .star)
    (.arr (.app (.var 0) Q019FixedType.P)
      (.app (.var 0) Q019FixedType.P))

theorem higherKindSchemeKind : HasKind [] higherKindScheme .star := by
  have pk : HasKind [.arr .star .star] Q019FixedType.P .star :=
    .all (.arr (.var rfl) (.var rfl))
  have hf : HasKind [.arr .star .star] (.var 0) (.arr .star .star) := .var rfl
  exact .all (.arr (.app hf pk) (.app hf pk))

theorem higherKindedInstantiation :
    HasType [] [] Term.identity
      (.arr higherKindScheme (.arr Q019FixedType.P Q019FixedType.P)) := by
  have hc : HasKind [] higherKindCtor (.arr .star .star) := .abs (.var rfl)
  have hp : HasKind [] Q019FixedType.P .star := .all (.arr (.var rfl) (.var rfl))
  have ordered : Ordered [] higherKindScheme
      (.arr Q019FixedType.P Q019FixedType.P) := by
    apply Ordered.elim
    apply Elim.conv (.inst .base hc)
    · exact .arr .beta .beta
    · exact .arr hp hp
  exact (literalArrowOrdered higherKindSchemeKind).2 ordered

end Problem5.Work.Q024OrderedInstances
