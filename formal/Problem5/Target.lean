import Problem5.Positive
import Problem5.Omega

namespace Problem5.Target

/-- Candidate formal statement. Equivalence to both source calculi awaits an audit. -/
def Separation : Prop := ∃ m : Term, Positive.Typable m ∧ ¬ Omega.Typable m

def Inclusion : Prop := ∀ m : Term, Positive.Typable m → Omega.Typable m

theorem incompatible (witness : Separation) (translate : Inclusion) : False := by
  obtain ⟨m, hp, hn⟩ := witness
  exact hn (translate m hp)

end Problem5.Target
