import Problem5.Work.Q120Pair
import Problem5.Work.Q120Strict
import Problem5.Work.Q120Schemes

namespace Problem5.Work.Q120Residual
open Q110Minimum (witness)
open Q120Pair (second IsAnswer)

/-- The complete ordered list from Q110/residual18/subjects.jsonl. -/
def subjects : List Term := [
  (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.var 3))))))),
  (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.var 2))))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.lam (.app (.var 2) (.app (.app (.var 2) (.var 1)) (.var 0)))))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.app (.var 1) (.app (.var 0) (.app (.var 1) (.lam (.var 1))))))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.app (.var 1) (.app (.app (.var 1) (.lam (.var 1))) (.var 0))))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.app (.app (.var 1) (.lam (.var 1))) (.app (.var 0) (.var 1))))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.lam (.var 0))))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) (.lam (.lam (.app (.app (.var 1) (.lam (.app (.var 1) (.var 2)))) (.var 0)))))),
  (.lam (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.var 2)))))),
  (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.lam (.var 0))))) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.var 2)))))),
  (.lam (.app (.app (.lam (.lam (.app (.var 0) (.app (.app (.var 0) (.var 1)) (.var 1))))) (.lam (.var 1))) (.lam (.lam (.lam (.var 2)))))),
  (.lam (.app (.app (.lam (.lam (.app (.var 0) (.lam (.app (.app (.var 1) (.var 2)) (.var 2)))))) (.lam (.var 1))) (.lam (.lam (.var 1))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.lam (.app (.var 2) (.app (.app (.var 2) (.var 1)) (.var 0))))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.var 1) (.app (.var 0) (.app (.var 1) (.lam (.var 1)))))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.var 1) (.app (.app (.var 1) (.lam (.var 1))) (.var 0)))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.app (.var 1) (.lam (.var 1))) (.app (.var 0) (.var 1)))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.lam (.var 0)))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.app (.var 1) (.lam (.app (.var 1) (.var 2)))) (.var 0))))),
  (.app (.lam (.app (.var 0) (.app (.var 0) (.lam (.var 0))))) (.lam (.lam (.lam (.app (.var 2) (.app (.app (.var 2) (.var 1)) (.var 0))))))),
  (.app (.lam (.app (.var 0) (.app (.var 0) (.lam (.var 0))))) (.lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))))),
  (.app (.lam (.app (.var 0) (.app (.var 0) (.lam (.var 0))))) (.lam (.lam (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.lam (.var 0)))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 0) (.var 1)))))) (.lam (.lam (.lam (.app (.var 2) (.app (.var 2) (.var 1))))))),
  (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 0) (.var 1)))))) (.lam (.lam (.app (.var 1) (.app (.var 1) (.lam (.var 1)))))))]

def isWinner (m : Term) := m == witness || m == second

theorem isWinner_iff : isWinner m = true ↔ m = witness ∨ m = second := by
  simp [isWinner]

private def parts := subjects.partition isWinner
private def rest := parts.2.partition (fun m => Q120Strict.subjects.contains m)

theorem exactLists : parts.1 = [witness, second] ∧
    rest = (Q120Strict.subjects, Q120Schemes.subjects) := by
  decide +kernel

theorem counts : subjects.length = 25 ∧ subjects.Nodup ∧
    Q120Strict.subjects.length = 8 ∧ Q120Schemes.subjects.length = 15 := by
  decide +kernel

theorem classify (h : m ∈ subjects) : isWinner m = true ∨ Omega.Typable m := by
  have side : m ∈ parts.1 ∨ m ∈ parts.2 := List.mem_partition.mp h
  rcases side with hit | other
  · left
    rw [exactLists.1] at hit
    simpa [isWinner_iff] using hit
  · right
    have which : m ∈ rest.1 ∨ m ∈ rest.2 := List.mem_partition.mp other
    rw [exactLists.2] at which
    exact which.elim Q120Strict.typable (Q120Schemes.typable m)

theorem answer (h : m ∈ subjects) : IsAnswer m ↔ m = witness ∨ m = second := by
  constructor
  · intro sep
    exact (classify h).elim isWinner_iff.mp (fun t => False.elim (sep.2.2.2 t))
  · rintro (rfl | rfl)
    · exact Q120Pair.pair.1
    · exact Q120Pair.pair.2.1

end Problem5.Work.Q120Residual
