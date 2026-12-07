import Problem5.Work.Q112SizeTwelve
import Problem5.Work.Q112SizeThirteenCover
import Problem5.Work.Q112RawThirteen

namespace Problem5.Work.Q112SizeThirteen

open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110SizeEleven (SeparatesAt)

/-- Every closed positive term with at most thirteen nodes admits a Curry Fω typing. -/
theorem targetThroughThirteen (closed : InScope 0 m) (small : nodes m ≤ 13)
    (positive : Positive.Typable m) : Omega.Typable m := by
  by_cases shorter : nodes m ≤ 12
  · exact Q112SizeTwelve.targetThroughTwelve closed shorter positive
  rcases Q112SizeThirteenCover.targetOrListed closed (by omega) positive with typed | listed
  · exact typed
  · exact False.elim (Q112RawThirteen.excludedAll listed positive)

/-- Every closed same-term separator has at least fourteen raw syntax nodes. -/
theorem fourteenNodeLowerBound (closed : InScope 0 m) (positive : Positive.Typable m)
    (obstructed : ¬ Omega.Typable m) : 14 ≤ nodes m := by
  by_cases small : nodes m ≤ 13
  · exact False.elim (obstructed (targetThroughThirteen closed small positive))
  · omega

/-- The least size is attained and lies between fourteen and twenty-four inclusive. -/
theorem minimumBounds :
    ∃ n, 14 ≤ n ∧ n ≤ 24 ∧ SeparatesAt n ∧ ∀ j, SeparatesAt j → n ≤ j := by
  obtain ⟨n, _, upper, attained, least⟩ := Q112SizeTwelve.minimumBounds
  obtain ⟨m, scope, size, source, target⟩ := attained
  exact ⟨n, size ▸ fourteenNodeLowerBound scope source target, upper,
    ⟨m, scope, size, source, target⟩, least⟩

/-- The original 28-node witness cannot have the least size. -/
theorem twentyEightNotMinimal : ¬ (∀ j, SeparatesAt j → 28 ≤ j) := by
  intro least
  have impossible := least 24 Q110Identity.separatorAt24
  omega

end Problem5.Work.Q112SizeThirteen
