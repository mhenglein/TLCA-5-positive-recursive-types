import Problem5.Work.Q110FiniteTyping
import Problem5.Work.Q110OrdinaryEleven
import Problem5.Work.Q110NegativeEleven
import Problem5.Work.Q110Identity

namespace Problem5.Work.Q110SizeEleven

open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110FiniteTyping (unresolvedAt separatorListed)
open Q110OrdinaryEleven (ordinary ordinarySound)
open Q110NegativeEleven (negativeCases excluded)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 100000000 in
private theorem residualsCovered :
    (unresolvedAt 11).all (fun m => ordinary m || negativeCases.contains m) = true := by
  decide

/-- Every closed, positive-recursive typable term through eleven nodes also has a Curry Fω typing. -/
theorem targetThroughEleven (closed : InScope 0 m) (small : nodes m ≤ 11)
    (positive : Positive.Typable m) : Omega.Typable m := by
  by_cases shorter : nodes m ≤ 10
  · exact Q110FiniteTyping.targetThroughTen closed shorter positive
  have size : nodes m = 11 := by omega
  by_cases typed : Omega.Typable m
  · exact typed
  have mem := separatorListed closed positive typed
  rw [size] at mem
  have casesLeft := List.all_eq_true.mp residualsCovered m mem
  rcases Bool.or_eq_true_iff.mp casesLeft with simple | negative
  · exact ordinarySound simple
  · exact False.elim (excluded (List.contains_iff_mem.mp negative) positive)

theorem twelveNodeLowerBound (closed : InScope 0 m) (positive : Positive.Typable m)
    (obstructed : ¬ Omega.Typable m) : 12 ≤ nodes m := by
  by_cases small : nodes m ≤ 11
  · exact False.elim (obstructed (targetThroughEleven closed small positive))
  · omega

/-- Exact pure-syntax sizes realized by closed same-term separators. -/
def SeparatesAt (n : Nat) : Prop :=
  ∃ m, InScope 0 m ∧ nodes m = n ∧ Positive.Typable m ∧ ¬ Omega.Typable m

private theorem leastBelow {P : Nat → Prop} (k : Nat) (hk : P k) :
    ∃ n, P n ∧ ∀ j, P j → n ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases smaller : ∃ j, j < k ∧ P j
    · obtain ⟨j, lt, hj⟩ := smaller
      exact ih j lt hj
    · exact ⟨k, hk, fun j hj => Nat.le_of_not_lt (fun lt => smaller ⟨j, lt, hj⟩)⟩

/-- The genuine global minimum exists and lies between twelve and twenty-four. -/
theorem minimumBounds : ∃ n, 12 ≤ n ∧ n ≤ 24 ∧ SeparatesAt n ∧ ∀ j, SeparatesAt j → n ≤ j := by
  have upper : SeparatesAt 24 := Q110Identity.separatorAt24
  obtain ⟨n, attained, least⟩ := leastBelow 24 upper
  obtain ⟨m, scope, size, source, target⟩ := attained
  exact ⟨n, size ▸ twelveNodeLowerBound scope source target, least 24 upper,
    ⟨m, scope, size, source, target⟩, least⟩

end Problem5.Work.Q110SizeEleven
