import Problem5.Work.Q027NormalTest

namespace Problem5.Work.Q031FixedObserver

open Q001Basis Q013
open Q027NormalTest

/-- Count the free occurrences of an index, including underneath further lambdas. -/
def occurrences (i : Nat) : Term → Nat
  | .var j => if i = j then 1 else 0
  | .lam b => occurrences (i+1) b
  | .app f u => occurrences i f + occurrences i u

end Problem5.Work.Q031FixedObserver
