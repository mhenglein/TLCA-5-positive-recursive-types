import Problem5.Work.Q118IndexExact
import Problem5.Work.Q118Row00
import Problem5.Work.Q118Row01
import Problem5.Work.Q118Row02
import Problem5.Work.Q118Row03
import Problem5.Work.Q118Row04
import Problem5.Work.Q118Row05
import Problem5.Work.Q118Row06
import Problem5.Work.Q118Row07
import Problem5.Work.Q118Row08
import Problem5.Work.Q118Row09
import Problem5.Work.Q118Row10
import Problem5.Work.Q118Row11
import Problem5.Work.Q118Row12
import Problem5.Work.Q115SizeFourteen

namespace Problem5.Work.Q118SizeFifteen
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110SizeEleven (SeparatesAt)
open Q118CoverageShapes (bucket projection)
open Q118Index

private theorem rows (k l : Nat) (hk : k+1 < 14) (hl : l < 14) :
    bucket fallback 14 k l = true := by
  have all : Q115BucketProof.AllFrom (fun j => ∀ i, i < 14 → bucket fallback 14 j i = true) 0 13 :=
    ⟨row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, trivial⟩
  exact Q115BucketProof.entry all (Nat.zero_le k) (by omega) l hl

private theorem projections : projection fallback 14 = true := by decide +kernel

/-- The tests and exact subject lists from the census, on every closed input. -/
theorem exhaustive (closed : InScope 0 m) (size : nodes m = 15) :
    Q110FiniteTyping.covered m = true ∨ Q110OrdinaryEleven.ordinary m = true ∨
    m ∈ Q118NegativeFifteen.negativeCases ∨ m ∈ Q118Positive.terms := by
  rw [← negExact, ← posExact]
  exact Q118CoverageLookup.classify (Q118CoverageShapes.exhaust rows projections m closed size)

theorem targetAtFifteen (closed : InScope 0 m) (size : nodes m = 15)
    (positive : Positive.Typable m) : Omega.Typable m := by
  rcases exhaustive closed size with early | ordinary | neg | pos
  · exact Q110FiniteTyping.coveredSound early positive
  · exact Q110OrdinaryEleven.ordinarySound ordinary
  · exact False.elim (Q118NegativeFifteen.excludedAll neg positive)
  · exact Q118Positive.typable pos

theorem noSeparatorAtFifteen : ¬ SeparatesAt 15 := by
  rintro ⟨m, closed, size, positive, excluded⟩
  exact excluded (targetAtFifteen closed size positive)

theorem targetThroughFifteen (closed : InScope 0 m) (size : nodes m ≤ 15)
    (positive : Positive.Typable m) : Omega.Typable m := by
  by_cases shorter : nodes m ≤ 14
  · exact Q115SizeFourteen.targetThroughFourteen closed shorter positive
  · exact targetAtFifteen closed (by omega) positive

theorem sixteenNodeLowerBound (closed : InScope 0 m) (source : Positive.Typable m)
    (target : ¬ Omega.Typable m) : 16 ≤ nodes m := by
  by_cases small : nodes m ≤ 15
  · exact False.elim (target (targetThroughFifteen closed small source))
  · omega

theorem minimumBounds :
    ∃ n, 16 ≤ n ∧ n ≤ 24 ∧ SeparatesAt n ∧ ∀ j, SeparatesAt j → n ≤ j := by
  obtain ⟨n, _, upper, attained, least⟩ := Q115SizeFourteen.minimumBounds
  obtain ⟨m, closed, size, source, target⟩ := attained
  exact ⟨n, size ▸ sixteenNodeLowerBound closed source target, upper,
    ⟨m, closed, size, source, target⟩, least⟩

end Problem5.Work.Q118SizeFifteen
