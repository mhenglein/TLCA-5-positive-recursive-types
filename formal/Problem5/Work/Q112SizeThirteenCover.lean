import Problem5.Work.Q112Enumeration
import Problem5.Work.Q112SizeThirteenList
import Problem5.Work.Q110OrdinaryEleven
import Problem5.Work.Q110Thirteen

namespace Problem5.Work.Q112SizeThirteenCover

open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110FiniteTyping (covered)
open Q110OrdinaryEleven (ordinary)

private def accepted (m : Term) : Bool :=
  covered m || ordinary m || Q110Thirteen.four.contains m || Q112SizeThirteenList.negativeCases.contains m

set_option maxRecDepth 240000
set_option maxHeartbeats 4000000000
set_option Elab.async false

-- The two limits bound the subjects per leaf and per theorem declaration.
certify_groups cover : accepted [0, 13, 500, 26000]

/-- Every positive, closed, thirteen-node subject has a target typing or is one
    of the 731 displayed terms. -/
theorem targetOrListed (closed : InScope 0 m) (size : nodes m = 13)
    (positive : Positive.Typable m) : Omega.Typable m ∨ m ∈ Q112SizeThirteenList.negativeCases := by
  have h := cover m ⟨closed, size⟩
  unfold accepted at h
  rcases Bool.or_eq_true_iff.mp h with yes | neg
  · rcases Bool.or_eq_true_iff.mp yes with earlier | four
    · rcases Bool.or_eq_true_iff.mp earlier with check | simple
      · exact Or.inl (Q110FiniteTyping.coveredSound check positive)
      · exact Or.inl (Q110OrdinaryEleven.ordinarySound simple)
    · exact Or.inl (Q110Thirteen.fourTypable (List.contains_iff_mem.mp four))
  · exact Or.inr (List.contains_iff_mem.mp neg)

end Problem5.Work.Q112SizeThirteenCover
