import Problem5.Work.Q110DoubleBound
import Problem5.Work.Q110IndexSeventeenExact
import Problem5.Work.Q110RowSeventeen00
import Problem5.Work.Q110RowSeventeen01
import Problem5.Work.Q110RowSeventeen02
import Problem5.Work.Q110RowSeventeen03
import Problem5.Work.Q110RowSeventeen04
import Problem5.Work.Q110RowSeventeen05
import Problem5.Work.Q110RowSeventeen06
import Problem5.Work.Q110RowSeventeen07
import Problem5.Work.Q110RowSeventeen08
import Problem5.Work.Q110RowSeventeen09
import Problem5.Work.Q110RowSeventeen10
import Problem5.Work.Q110RowSeventeen11
import Problem5.Work.Q110RowSeventeen12
import Problem5.Work.Q110RowSeventeen13
import Problem5.Work.Q110RowSeventeen14
import Problem5.Work.Q110SizeSixteen

namespace Problem5.Work.Q110SizeSeventeen
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110SizeEleven (SeparatesAt)
open Q110Head (Least)
open Q110CoverageSeventeen (bucket)
open Q110IndexSeventeen

private theorem rows (k i : Nat) (hk : k+1 < 16) (hi : i < 16) :
    bucket fallback k i = true := by
  have all : Q115BucketProof.AllFrom (fun j => ∀ l, l < 16 → bucket fallback j l = true) 0 15 :=
    ⟨row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, trivial⟩
  exact Q115BucketProof.entry all (Nat.zero_le k) (by omega) i hi

/-- The restricted traversal needs only minimality. -/
theorem classified (h : Least m) (sz : nodes m = 17) :
    Q110FiniteTyping.covered m = true ∨ Q110OrdinaryEleven.ordinary m = true ∨
    m ∈ Q110NegativeSeventeen.negativeCases ∨ m ∈ Q110TargetSeventeen.terms := by
  rw [← negExact, ← posExact]
  apply Q118CoverageLookup.classify
  have result := Q110CoverageSeventeen.exhaust rows h sz
  simpa only [same] using result

theorem noLeast (h : Least m) (sz : nodes m = 17) : False := by
  rcases classified h sz with early | ordinary | neg | pos
  · exact h.sep.2 (Q110FiniteTyping.coveredSound early h.sep.1)
  · exact h.sep.2 (Q110OrdinaryEleven.ordinarySound ordinary)
  · exact Q110NegativeSeventeen.excludedAll neg h.sep.1
  · exact h.sep.2 (Q110TargetSeventeen.typable pos)

/-- C176 makes every putative separator of size seventeen a least separator. -/
theorem eighteenNodeLowerBound (closed : InScope 0 m) (source : Positive.Typable m)
    (target : ¬ Omega.Typable m) : 18 ≤ nodes m := by
  have lb := Q110SizeSixteen.seventeenNodeLowerBound closed source target
  by_cases eq : nodes m = 17
  · exfalso
    apply noLeast _ eq
    refine ⟨closed,⟨source,target⟩,?_⟩
    intro w sc sep
    rw [eq]
    exact Q110SizeSixteen.seventeenNodeLowerBound sc sep.1 sep.2
  · omega

theorem targetThroughSeventeen (closed : InScope 0 m) (size : nodes m ≤ 17)
    (positive : Positive.Typable m) : Omega.Typable m := by
  apply Classical.byContradiction
  intro bad
  have := eighteenNodeLowerBound closed positive bad
  omega

theorem minimumBounds :
    ∃ n, 18 ≤ n ∧ n ≤ 20 ∧ SeparatesAt n ∧ ∀ j, SeparatesAt j → n ≤ j := by
  obtain ⟨n, _, _, attained, least⟩ := Q110SizeSixteen.minimumBounds
  have upper := least 20 Q110DoubleBound.separatorAt20
  obtain ⟨m, closed, size, source, target⟩ := attained
  exact ⟨n, size ▸ eighteenNodeLowerBound closed source target, upper,
    ⟨m, closed, size, source, target⟩, least⟩

end Problem5.Work.Q110SizeSeventeen
