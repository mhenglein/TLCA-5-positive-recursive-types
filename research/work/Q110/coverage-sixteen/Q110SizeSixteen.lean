import Problem5.Work.Q110IndexSixteenExact
import Problem5.Work.Q110RowSixteen00
import Problem5.Work.Q110RowSixteen01
import Problem5.Work.Q110RowSixteen02
import Problem5.Work.Q110RowSixteen03
import Problem5.Work.Q110RowSixteen04
import Problem5.Work.Q110RowSixteen05
import Problem5.Work.Q110RowSixteen06
import Problem5.Work.Q110RowSixteen07
import Problem5.Work.Q110RowSixteen08
import Problem5.Work.Q110RowSixteen09
import Problem5.Work.Q110RowSixteen10
import Problem5.Work.Q110RowSixteen11
import Problem5.Work.Q110RowSixteen12
import Problem5.Work.Q110RowSixteen13
import Problem5.Work.Q118SizeFifteen

namespace Problem5.Work.Q110SizeSixteen
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110SizeEleven (SeparatesAt)
open Q110Head (Least)
open Q110CoverageSixteen (bucket)
open Q110IndexSixteen

private theorem rows (k i : Nat) (hk : k+1 < 15) (hi : i < 15) :
    bucket fallback k i = true := by
  have all : Q115BucketProof.AllFrom (fun j => ∀ l, l < 15 → bucket fallback j l = true) 0 14 :=
    ⟨row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, trivial⟩
  exact Q115BucketProof.entry all (Nat.zero_le k) (by omega) i hi

/-- The restricted traversal needs only minimality. -/
theorem classified (h : Least m) (sz : nodes m = 16) :
    Q110FiniteTyping.covered m = true ∨ Q110OrdinaryEleven.ordinary m = true ∨
    m ∈ Q110NegativeSixteen.negativeCases ∨ m ∈ Q110StrictSixteenTable.terms := by
  rw [← negExact, ← posExact]
  apply Q118CoverageLookup.classify
  have result := Q110CoverageSixteen.exhaust rows h sz
  simpa only [fallback, Q110SixteenCuts.necessary h, Bool.false_or] using result

theorem noLeast (h : Least m) (sz : nodes m = 16) : False := by
  rcases classified h sz with early | ordinary | neg | pos
  · exact h.sep.2 (Q110FiniteTyping.coveredSound early h.sep.1)
  · exact h.sep.2 (Q110OrdinaryEleven.ordinarySound ordinary)
  · exact Q110NegativeSixteen.excludedAll neg h.sep.1
  · exact h.sep.2 (Q110StrictSixteenTable.typable pos)

/-- Q118 makes every putative separator of size sixteen a least separator. -/
theorem seventeenNodeLowerBound (closed : InScope 0 m) (source : Positive.Typable m)
    (target : ¬ Omega.Typable m) : 17 ≤ nodes m := by
  have lb := Q118SizeFifteen.sixteenNodeLowerBound closed source target
  by_cases eq : nodes m = 16
  · exfalso
    apply noLeast _ eq
    refine ⟨closed,⟨source,target⟩,?_⟩
    intro w sc sep
    rw [eq]
    exact Q118SizeFifteen.sixteenNodeLowerBound sc sep.1 sep.2
  · omega

theorem targetThroughSixteen (closed : InScope 0 m) (size : nodes m ≤ 16)
    (positive : Positive.Typable m) : Omega.Typable m := by
  apply Classical.byContradiction
  intro bad
  have := seventeenNodeLowerBound closed positive bad
  omega

theorem minimumBounds :
    ∃ n, 17 ≤ n ∧ n ≤ 24 ∧ SeparatesAt n ∧ ∀ j, SeparatesAt j → n ≤ j := by
  obtain ⟨n, _, upper, attained, least⟩ := Q118SizeFifteen.minimumBounds
  obtain ⟨m, closed, size, source, target⟩ := attained
  exact ⟨n, size ▸ seventeenNodeLowerBound closed source target, upper,
    ⟨m, closed, size, source, target⟩, least⟩

end Problem5.Work.Q110SizeSixteen
