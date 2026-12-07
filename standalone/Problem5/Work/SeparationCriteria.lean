import Problem5.Work.Q021Matching
import Problem5.Work.Q017IdentityTypes

namespace Problem5.Work.SeparationCriteria
open Q001Basis Q016Identity

private theorem preservation : SubjectReduction := @Q015Reduction.typableSubjectReduction

/-- The last positive direction can be prescribed before finding the operator. -/
theorem finalIdentity (dir : Bool) : Target.Separation ↔
    ∃ h a n, ∃ (o : Slot) (z : Positive.Ty), o.fold = dir ∧ Ordinary [] h a ∧
      Positive.HasType [] (feed n h) (.arr o.signature z) ∧ Omega.Typable (feed n h) ∧
      ¬Omega.Typable (.app (feed n h) Term.identity) :=
  directionalBoundary preservation dir

theorem finalIdentityDomains : Target.Separation ↔
    ∃ h a n, ∃ (o : Slot) (z : Positive.Ty), Ordinary [] h a ∧
      Positive.HasType [] (feed n h) (.arr o.signature z) ∧ Omega.Typable (feed n h) ∧
      ¬∃ u v, Omega.HasType [] [] (feed n h) (.arr u v) ∧ Omega.HasType [] [] Term.identity u :=
  identityDomain preservation

/-- Refining to one recursive body leaves exactly two tests of the same argument. -/
theorem twoIdentities (b : Positive.Ty) (ok : Positive.valid (.mu b) = true) (first : Bool) :
    (∃ c a, Typed [] c a ∧ OneBody b c ∧ ¬Omega.Typable c.erase) ↔
    ∃ h a, Ordinary [] h (.arr (operation b ok first).signature
      (.arr (operation b ok (!first)).signature a)) ∧
      Omega.Typable (.app h Term.identity) ∧ ¬Omega.Typable (feed 2 h) :=
  oneBodyBoundary preservation b ok first

open Q019FixedType (P test)

/-- No metatheory hypothesis remains in the fixed closed typing test. -/
theorem fixedTest : Target.Separation ↔
    ∃ c a, Typed [] c a ∧ ¬Omega.HasType [] [] (test 1 (fun _ => 0) c) (.arr P P) :=
  Q019FixedType.fixedTypeCriterion preservation

theorem fixedOneBody (hc : Typed [] c a) (only : OneBody b c)
    (ok : Positive.valid (.mu b) = true) (first : Bool) :
    let ix := fun o : Slot => if o.fold = first then 1 else 0
    Ordinary [] (test 2 ix c) (.arr (operation b ok first).signature
      (.arr (operation b ok (!first)).signature (.arr (.var 0) (.var 0)))) ∧
      (Omega.Typable c.erase ↔ Omega.HasType [] [] (test 2 ix c) (.arr P (.arr P P))) :=
  Q019FixedType.oneBodyFixed preservation hc only ok first

/-- At a domain that cannot expose a universal, the identity can add only
    vacuous universal binders to its output, up to constructor conversion. -/
theorem identityAtRigidDomain (ha : Omega.HasKind d a .star) (hb : Omega.HasKind d b .star)
    (rigid : Q017IdentityTypes.NoUniversal a) :
    Omega.HasType d [] Term.identity (.arr a b) ↔
      ∃ ks, Omega.Conv b (Q017IdentityTypes.vacuous ks a) :=
  (Q021Matching.literalArrow ha).trans
    (Q017IdentityTypes.rigidVariable (i := 0) rfl ha hb rigid)

end Problem5.Work.SeparationCriteria
