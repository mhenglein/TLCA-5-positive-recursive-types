import Problem5.Work.Q111Literal
import Problem5.Work.Q111Part0
import Problem5.Work.Q111Part1
import Problem5.Work.Q111Part2
import Problem5.Work.Q111Part3

namespace Problem5.Work.Q111Minimum
open Q111Literal
open Q039LinearExpansion (nodes)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

def subjects : List Term :=
  Q111Part0.subjects ++ Q111Part1.subjects ++ Q111Part2.subjects ++ Q111Part3.subjects

theorem exactList : family clients callbacks = subjects := by rfl

private theorem source {xs : List {m : Term // ¬ Positive.Typable m}}
    (eq : xs.map Subtype.val = ys) (mem : m ∈ ys) : ¬ Positive.Typable m := by
  rw [← eq] at mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact a.property

theorem excluded (lit : Literal m) (small : nodes m < 24) : ¬ Positive.Typable m := by
  have hit := covered lit small
  rw [exactList] at hit
  simp only [subjects,List.mem_append] at hit
  rcases hit with ((a|b)|c)|d
  · exact source Q111Part0.same a
  · exact source Q111Part1.same b
  · exact source Q111Part2.same c
  · exact source Q111Part3.same d

theorem minimum :
    (∃ m, Literal m ∧ nodes m = 24 ∧ Positive.Typable m ∧ ¬ Omega.Typable m) ∧
    ∀ m, Literal m → Positive.Typable m → 24 ≤ nodes m :=
  ⟨⟨_,attained⟩,fun _ lit pos => Nat.le_of_not_lt fun lt => excluded lit lt pos⟩

end Problem5.Work.Q111Minimum
