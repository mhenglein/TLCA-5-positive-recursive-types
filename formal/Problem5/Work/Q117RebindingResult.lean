import Problem5.Work.Q117Rebinding
import Problem5.Work.Q117RebindingNegative
import Problem5.Work.Q117RebindingPositive
import Problem5.Work.Q117RebindingOmega

namespace Problem5.Work.Q117RebindingResult
open Q117Rebinding (Removal variants)

private def accepted (m : Term) : Bool :=
  Q117RebindingNegative.terms.contains m || Q117RebindingPositive.terms.contains m ||
    (m == Q117RebindingOmega.subject)

private theorem checked : variants.all accepted = true := by decide +kernel

/-- A positively typable term produced by any single-binder removal has an unrestricted Fω typing. -/
theorem target (edit : Removal 0 Q110Identity.witness m) (source : Positive.Typable m) :
    Omega.Typable m := by
  have ok := List.all_eq_true.mp checked m (Q117Rebinding.exact.mpr edit)
  rcases Bool.or_eq_true_iff.mp ok with early | higher
  · rcases Bool.or_eq_true_iff.mp early with neg | pos
    · exact False.elim (Q117RebindingNegative.excluded (List.contains_iff_mem.mp neg) source)
    · exact Q117RebindingPositive.typable (List.contains_iff_mem.mp pos)
  · exact (beq_iff_eq.mp higher) ▸ Q117RebindingOmega.typable

theorem classification (edit : Removal 0 Q110Identity.witness m) :
    Q001Basis.InScope 0 m ∧ Q039LinearExpansion.nodes m = 23 ∧
      ¬ (Positive.Typable m ∧ ¬ Omega.Typable m) := by
  refine ⟨Q117Rebinding.preservesScope edit Q110Identity.closed, ?_, ?_⟩
  · have size := Q117Rebinding.exactSize edit
    rw [Q110Identity.size] at size
    omega
  · exact fun ⟨source, obstruction⟩ => obstruction (target edit source)

end Problem5.Work.Q117RebindingResult
