import Problem5.Work.Q110OrdinaryEleven
import Problem5.Work.Q118CoverageShapes

namespace Problem5.Work.Q118CoverageLookup
open Q039LinearExpansion (nodes)

/-- In the census a lambda precedes applications, which are ordered by left size.
    The key only guides descent. At a hit we check the entire raw term. -/
def key (acc : Nat) : Term → Nat
  | .var i => 32 * acc + i
  | .lam b => key (32 * acc + 14) b
  | .app f u => key (key (32 * acc + 14 + nodes f) f) u

inductive Tree where
  | empty
  | node (k : Nat) (pivot : Term) (left right : Tree)
  | join (firstRight : Nat) (left right : Tree)

def subjects : Tree → List Term
  | .empty => []
  | .node _ p l r => subjects l ++ p :: subjects r
  | .join _ l r => subjects l ++ subjects r

def lookup (n : Nat) (m : Term) : Tree → Bool
  | .empty => false
  | .node k p l r =>
      if n < k then lookup n m l else if k < n then lookup n m r else m == p
  | .join k l r => if n < k then lookup n m l else lookup n m r

theorem lookupSound (t : Tree) (h : lookup n m t = true) : m ∈ subjects t := by
  induction t with
  | empty => contradiction
  | node k p l r hl hr =>
    simp only [subjects, List.mem_append, List.mem_cons]
    simp only [lookup] at h
    split at h
    · exact Or.inl (hl h)
    · split at h
      · exact Or.inr (Or.inr (hr h))
      · exact Or.inr (Or.inl (beq_iff_eq.mp h))
  | join k l r hl hr =>
    simp only [subjects, List.mem_append]
    simp only [lookup] at h
    split at h
    · exact Or.inl (hl h)
    · exact Or.inr (hr h)

def test (neg pos : Tree) (m : Term) : Bool :=
  Q110FiniteTyping.covered m || Q110OrdinaryEleven.ordinary m ||
  lookup (key 0 m) m neg || lookup (key 0 m) m pos

theorem classify (hit : Q110FiniteTyping.covered m = true ∨ test neg pos m = true) :
    Q110FiniteTyping.covered m = true ∨ Q110OrdinaryEleven.ordinary m = true ∨
    m ∈ subjects neg ∨ m ∈ subjects pos := by
  rcases hit with first | rest
  · exact .inl first
  rcases Bool.or_eq_true_iff.mp rest with rest | listed
  · rcases Bool.or_eq_true_iff.mp rest with early | excluded
    · rcases Bool.or_eq_true_iff.mp early with first | ordinary
      · exact .inl first
      · exact .inr (.inl ordinary)
    · exact .inr (.inr (.inl (lookupSound _ excluded)))
  · exact .inr (.inr (.inr (lookupSound _ listed)))

end Problem5.Work.Q118CoverageLookup
