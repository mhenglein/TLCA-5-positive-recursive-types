import Problem5.Work.Q120NamesSource
import Problem5.Work.Q120Padding
import Problem5.Work.Q120Rows

namespace Problem5.Work.Q120Complete
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110Head (Least)
open Q110Minimum (witness callback)
open Q120Pair (IsAnswer second)

theorem exhaustive : Q120Padding.Complete := Q120Padding.byRows Q120Rows.rows

theorem minimum (sc : InScope 0 m) (source : Positive.Typable m)
    (target : ¬ Omega.Typable m) : 18 ≤ nodes m :=
  Q120Padding.minimum exhaustive sc source target

/-- Exact size and literal equality of raw de Bruijn terms. -/
theorem classification (m : Term) :
    (InScope 0 m ∧ nodes m = 18 ∧ Positive.Typable m ∧ ¬ Omega.Typable m) ↔
      m = witness ∨ m = second :=
  Q120Padding.classification exhaustive m

/-- The same statement with explicit names, including capture-free μ substitution. -/
theorem named (m : Term) :
    (InScope 0 m ∧ nodes m = 18 ∧ Q120NamesSource.NamedPositive m ∧
      ¬ Q120Names.NamedTyping m) ↔ m = witness ∨ m = second :=
  Q120NamesSource.transfer classification m

/-- Global minimality among all closed competitors. -/
theorem least (m : Term) : Least m ↔ m = witness ∨ m = second := by
  constructor
  · intro h
    apply (classification m).mp
    have upper := h.least _ Q110Minimum.closed Q120Pair.pair.1.2.2
    rw [Q110Minimum.size] at upper
    exact ⟨h.closed, Nat.le_antisymm upper (minimum h.closed h.sep.1 h.sep.2),h.sep⟩
  · intro which
    obtain ⟨closed,size,sep⟩ := (classification m).mpr which
    refine ⟨closed,sep,?_⟩
    intro w sc s
    rw [size]
    exact minimum sc s.1 s.2

theorem two : Least witness ∧ Least second ∧ witness ≠ second :=
  ⟨(least _).mpr (.inl rfl),(least _).mpr (.inr rfl),Q120Pair.pair.2.2⟩

/-- Variable occurrences, applications, lambdas. -/
def count : Term → Nat × Nat × Nat
  | .var _ => (1,0,0)
  | .app f u =>
    let (a,b,c) := count f
    let (x,y,z) := count u
    (a+x,b+y+1,c+z)
  | .lam b =>
    let (x,y,z) := count b
    (x,y,z+1)

theorem profile (h : Least m) : count m = (7,6,5) := by
  rcases (least m).mp h with rfl | rfl <;> rfl

def reduct : Term := .lam (.app callback (.app callback (.var 0)))

theorem common : Q013.Beta witness reduct ∧ Q013.Beta second reduct :=
  ⟨.lam (.root (b := Q110Minimum.client) (a := callback)),
   .root (b := Q120Pair.inner) (a := callback)⟩

end Problem5.Work.Q120Complete
