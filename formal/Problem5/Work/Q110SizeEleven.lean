import Problem5.Work.Q110FiniteTyping
import Problem5.Work.Q110OrdinaryEleven
import Problem5.Work.Q110NegativeEleven
import Problem5.Work.Q110Identity

namespace Problem5.Work.Q110SizeEleven

open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110OrdinaryEleven (ordinary ordinarySound)
open Q110NegativeEleven (negativeCases excluded)

private def accepted (m : Term) : Bool :=
  Q110FiniteTyping.covered m || ordinary m || negativeCases.contains m

/-- After k leading lambdas, fix the left size of the first application.
    The right size is forced since the entire subject has eleven nodes. -/
private def bucket (k left : Nat) : Bool :=
  if k + left < 10 then
    (Q110FiniteTyping.termsAt k left).all fun f =>
      (Q110FiniteTyping.termsAt k (10-k-left)).all fun u =>
        accepted (Q001Basis.closeTerm k (.app f u))
  else true

set_option maxRecDepth 180000 in
set_option maxHeartbeats 100000000 in
private theorem buckets (k i : Nat) (hk : k < 9) (hi : i < 10) : bucket k i = true := by
  have ks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  have is : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    clear hk hi <;> as_aux_lemma => decide

private theorem projections :
    (List.range 10).all (fun i => accepted (Q001Basis.closeTerm 10 (.var i))) = true := by decide

private theorem allEleven (m : Term) (scope : InScope k m) (total : k + nodes m = 11) :
    accepted (Q001Basis.closeTerm k m) = true := by
  induction m generalizing k with
  | var i =>
    have eq : k = 10 := by simp only [nodes] at total; omega
    subst k
    exact List.all_eq_true.mp projections i (List.mem_range.mpr scope)
  | lam b ih =>
    exact ih scope (by simp only [nodes] at total; omega)
  | app f u _ _ =>
    have fp : 0 < nodes f := by cases f <;> simp [nodes]
    have up : 0 < nodes u := by cases u <;> simp [nodes]
    simp only [nodes] at total
    have feasible : k + nodes f < 10 := by omega
    have row := buckets k (nodes f) (by omega) (by omega)
    simp only [bucket, if_pos feasible] at row
    have mem := List.all_eq_true.mp row f
      (Q110FiniteTyping.memTermsAt scope.1)
    have right : 10 - k - nodes f = nodes u := by omega
    rw [right] at mem
    exact List.all_eq_true.mp mem u (Q110FiniteTyping.memTermsAt scope.2)
/-- Every closed, positive-recursive typable term through eleven nodes also has a Curry Fω typing. -/
theorem targetThroughEleven (closed : InScope 0 m) (small : nodes m ≤ 11)
    (positive : Positive.Typable m) : Omega.Typable m := by
  by_cases shorter : nodes m ≤ 10
  · exact Q110FiniteTyping.targetThroughTen closed shorter positive
  have size : nodes m = 11 := by omega
  have ok := allEleven m closed (by omega)
  change (Q110FiniteTyping.covered m || ordinary m || negativeCases.contains m) = true at ok
  rcases Bool.or_eq_true_iff.mp ok with target | negative
  · rcases Bool.or_eq_true_iff.mp target with positiveCheck | simple
    · exact Q110FiniteTyping.coveredSound positiveCheck positive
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
