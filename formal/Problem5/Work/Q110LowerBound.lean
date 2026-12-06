import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q110LowerBound

open Problem5
open Q013 (Beta)
open Q001Basis (InScope)
open Problem5.Work.Q039LinearExpansion (nodes Separates)
open Problem5.Work.Q031FixedObserver (occurrences)

theorem nodesAtLeastOne (m : Term) : 1 ≤ nodes m := by
  induction m with
  | var => simp [nodes]
  | lam b ih => simp [nodes]
  | app f u ihf ihu => simp [nodes]

theorem closedNodesAtLeastTwo {m : Term} (scope : InScope 0 m) :
    2 ≤ nodes m := by
  induction m with
  | var i =>
      simp [InScope] at scope
  | lam b ih =>
      have positive := nodesAtLeastOne b
      simp [nodes]
      omega
  | app f u ihf ihu =>
      obtain ⟨sf, su⟩ := scope
      have hf := ihf sf
      have hu := ihu su
      simp [nodes]
      omega

theorem duplicateNodesAtLeastThree {i : Nat} {b : Term}
    (many : 2 ≤ occurrences i b) : 3 ≤ nodes b := by
  induction b generalizing i with
  | var j =>
      simp [occurrences] at many
      split at many <;> omega
  | lam b ih =>
      have h := ih (i := i + 1) (by simpa [occurrences] using many)
      simp [nodes]
      omega
  | app f u ihf ihu =>
      simp only [occurrences] at many
      simp only [nodes]
      by_cases hf : 2 ≤ occurrences i f
      · have h := ihf hf
        omega
      · by_cases hu : 2 ≤ occurrences i u
        · have h := ihu hu
          omega
        · have hf' : occurrences i f < 2 := by omega
          have hu' : occurrences i u < 2 := by omega
          have fone := nodesAtLeastOne f
          have uone := nodesAtLeastOne u
          omega

theorem betaNodesAtLeastFour {m n : Term} (step : Beta m n) :
    4 ≤ nodes m := by
  induction step with
  | @root b a =>
      have body := nodesAtLeastOne b
      have arg := nodesAtLeastOne a
      simp [nodes]
      omega
  | @lam b b' step ih =>
      simp [nodes]
      omega
  | @left f f' a step ih =>
      have arg := nodesAtLeastOne a
      simp [nodes]
      omega
  | @right f a a' step ih =>
      have fn := nodesAtLeastOne f
      simp [nodes]
      omega

theorem betaClosedNodesAtLeastFive {m n : Term}
    (scope : InScope 0 m) (step : Beta m n) :
    5 ≤ nodes m := by
  induction step with
  | @root b a =>
      obtain ⟨_, argScope⟩ := scope
      have body := nodesAtLeastOne b
      have arg := closedNodesAtLeastTwo argScope
      simp [nodes]
      omega
  | @lam b b' step ih =>
      have lower := betaNodesAtLeastFour step
      simp [nodes]
      omega
  | @left f f' a step ih =>
      obtain ⟨fnScope, _⟩ := scope
      have lower := ih fnScope
      have arg := nodesAtLeastOne a
      simp [nodes]
      omega
  | @right f a a' step ih =>
      obtain ⟨_, argScope⟩ := scope
      have lower := ih argScope
      have fn := nodesAtLeastOne f
      simp [nodes]
      omega

theorem separatorNodesAtLeastFive {m : Term}
    {a : Positive.Ty} (positive : Positive.HasType [] m a)
    (untypable : ¬Omega.Typable m) :
    5 ≤ nodes m := by
  obtain ⟨n, step⟩ := Q039LinearExpansion.separatorHasRedex
    ⟨⟨[], a, by simp, positive⟩, untypable⟩
  exact betaClosedNodesAtLeastFive (Q001Basis.scopeOfPositive positive) step

end Problem5.Work.Q110LowerBound
