import Problem5.Work.Q116Pruning
import Problem5.Work.Q116PruningPositive
import Problem5.Work.Q116PruningNegative
import Problem5.Work.Q110FiniteTyping
import Problem5.Work.Q110OrdinaryEleven
import Problem5.Work.Q110OneGapTarget

namespace Problem5.Work.Q116PruningResult
open Q116Pruning (Reach proper)

private def accepted (m : Term) : Bool :=
  Q110FiniteTyping.covered m || Q110OrdinaryEleven.ordinary m ||
    Q116PruningPositive.terms.contains m || (m == Q110Shorter.shortWitness) ||
    Q116PruningNegative.terms.contains m

private theorem checked : proper.all accepted = true := by decide +kernel

private theorem acceptedSound (ok : accepted m = true) (positive : Positive.Typable m) :
    Omega.Typable m := by
  rcases Bool.or_eq_true_iff.mp ok with earlier | excluded
  · rcases Bool.or_eq_true_iff.mp earlier with earlier | known
    · rcases Bool.or_eq_true_iff.mp earlier with early | poly
      · rcases Bool.or_eq_true_iff.mp early with direct | ordinary
        · exact Q110FiniteTyping.coveredSound direct positive
        · exact Q110OrdinaryEleven.ordinarySound ordinary
      · exact Q116PruningPositive.typable (List.contains_iff_mem.mp poly)
    · exact (beq_iff_eq.mp known) ▸ Q110OneGapTarget.shortWitnessOmega
  · exact False.elim (Q116PruningNegative.excluded (List.contains_iff_mem.mp excluded) positive)

/-- Every positively typable proper pruning of the 24-node witness has an Fω typing. -/
theorem properTarget (steps : Reach Q110Identity.witness m) (changed : m ≠ Q110Identity.witness)
    (positive : Positive.Typable m) : Omega.Typable m := by
  have member : m ∈ proper := List.mem_filter.mpr ⟨Q116Pruning.covers steps, by
    simpa only [bne_iff_ne] using changed⟩
  exact acceptedSound (List.all_eq_true.mp checked m member) positive

/-- Among all results of repeated application deletion, precisely the original term separates. -/
theorem separates_iff_original (steps : Reach Q110Identity.witness m) :
    (Positive.Typable m ∧ ¬ Omega.Typable m) ↔ m = Q110Identity.witness := by
  constructor
  · rintro ⟨source, obstruction⟩
    by_cases same : m = Q110Identity.witness
    · exact same
    · exact False.elim (obstruction (properTarget steps same source))
  · rintro rfl
    exact ⟨⟨[], _, by simp, Q110Identity.positive⟩, Q110Identity.noOmega⟩

end Problem5.Work.Q116PruningResult
