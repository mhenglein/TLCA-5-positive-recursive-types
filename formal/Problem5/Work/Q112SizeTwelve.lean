import Problem5.Work.Q110SizeEleven
import Problem5.Work.Q112NegativeTwelve
import Problem5.Work.Q112Enumeration

namespace Problem5.Work.Q112SizeTwelve
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110FiniteTyping (covered)
open Q110OrdinaryEleven (ordinary ordinarySound)

open Q112NegativeTwelve (negativeCases excluded)

private def accepted (m : Term) : Bool :=
  covered m || ordinary m || negativeCases.contains m

set_option maxRecDepth 180000 in
set_option maxHeartbeats 1000000000 in
private theorem allTwelve : Q112Enumeration.Safe 0 accepted (.hole 12) :=
  certify_terms 0 12 batch 500

/-- Every closed positive term through twelve nodes admits a Curry Fω typing. -/
theorem targetThroughTwelve (closed : InScope 0 m) (small : nodes m ≤ 12)
    (positive : Positive.Typable m) : Omega.Typable m := by
  by_cases shorter : nodes m ≤ 11
  · exact Q110SizeEleven.targetThroughEleven closed shorter positive
  have ok := allTwelve m ⟨closed, by omega⟩
  change (covered m || ordinary m || negativeCases.contains m) = true at ok
  rcases Bool.or_eq_true_iff.mp ok with target | negative
  · rcases Bool.or_eq_true_iff.mp target with first | simple
    · exact Q110FiniteTyping.coveredSound first positive
    · exact ordinarySound simple
  · exact False.elim (excluded (List.contains_iff_mem.mp negative) positive)

/-- Every closed same-term separator has at least thirteen raw syntax nodes. -/
theorem thirteenNodeLowerBound (closed : InScope 0 m) (positive : Positive.Typable m)
    (obstructed : ¬ Omega.Typable m) : 13 ≤ nodes m := by
  by_cases small : nodes m ≤ 12
  · exact False.elim (obstructed (targetThroughTwelve closed small positive))
  · omega

/-- The smallest closed separator exists and its size is between thirteen and twenty-four. -/
theorem minimumBounds :
    ∃ n, 13 ≤ n ∧ n ≤ 24 ∧ Q110SizeEleven.SeparatesAt n ∧
      ∀ j, Q110SizeEleven.SeparatesAt j → n ≤ j := by
  obtain ⟨n, _, upper, attained, least⟩ := Q110SizeEleven.minimumBounds
  obtain ⟨m, scope, size, source, target⟩ := attained
  exact ⟨n, size ▸ thirteenNodeLowerBound scope source target, upper,
    ⟨m, scope, size, source, target⟩, least⟩

end Problem5.Work.Q112SizeTwelve
