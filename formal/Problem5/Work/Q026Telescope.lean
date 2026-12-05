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

end Problem5.Work.Q026Telescope
