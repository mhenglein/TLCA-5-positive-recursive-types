import Problem5.Work.Q115CoverageA
import Problem5.Work.Q115CoverageB
import Problem5.Work.Q115CoverageC
import Problem5.Work.Q112SizeThirteen

namespace Problem5.Work.Q115SizeFourteen
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110SizeEleven (SeparatesAt)
open Q115FourteenTest (fallback)
open Q115ShapeCover (bucket projection)

private theorem rows (k l : Nat) (hk : k < 12) (hl : l < 13) : bucket fallback k l = true := by
  have all : Q115BucketProof.AllFrom (fun j => ∀ i, i < 13 → bucket fallback j i = true) 0 12 :=
    ⟨Q115CoverageC.row0, Q115CoverageA.row1, Q115CoverageB.row2, Q115CoverageC.row3,
     Q115CoverageB.row4, Q115CoverageA.row5, Q115CoverageA.row6, Q115CoverageC.row7,
     Q115CoverageC.row8, Q115CoverageC.row9, Q115CoverageC.row10, Q115CoverageC.row11, trivial⟩
  exact Q115BucketProof.entry all (Nat.zero_le k) hk l hl

private theorem projections : projection fallback = true := by decide +kernel

/-- Every closed, positively typable term of exactly fourteen nodes has a Curry Fω typing. -/
theorem targetAtFourteen (closed : InScope 0 m) (size : nodes m = 14)
    (positive : Positive.Typable m) : Omega.Typable m := by
  rcases Q115ShapeCover.allFourteen rows projections m closed size with typed | accepted
  · exact typed
  · exact Q115FourteenTest.fallbackSound accepted positive

theorem noSeparatorAtFourteen : ¬ SeparatesAt 14 := by
  rintro ⟨m, closed, size, positive, excluded⟩
  exact excluded (targetAtFourteen closed size positive)

theorem targetThroughFourteen (closed : InScope 0 m) (size : nodes m ≤ 14)
    (positive : Positive.Typable m) : Omega.Typable m := by
  by_cases shorter : nodes m ≤ 13
  · exact Q112SizeThirteen.targetThroughThirteen closed shorter positive
  · exact targetAtFourteen closed (by omega) positive

theorem fifteenNodeLowerBound (closed : InScope 0 m) (source : Positive.Typable m)
    (target : ¬ Omega.Typable m) : 15 ≤ nodes m := by
  by_cases small : nodes m ≤ 14
  · exact False.elim (target (targetThroughFourteen closed small source))
  · omega

/-- The smallest separator exists and has between fifteen and twenty-four nodes, inclusive. -/
theorem minimumBounds :
    ∃ n, 15 ≤ n ∧ n ≤ 24 ∧ SeparatesAt n ∧ ∀ j, SeparatesAt j → n ≤ j := by
  obtain ⟨n, _, upper, attained, least⟩ := Q112SizeThirteen.minimumBounds
  obtain ⟨m, closed, size, source, target⟩ := attained
  exact ⟨n, size ▸ fifteenNodeLowerBound closed source target, upper,
    ⟨m, closed, size, source, target⟩, least⟩

end Problem5.Work.Q115SizeFourteen
