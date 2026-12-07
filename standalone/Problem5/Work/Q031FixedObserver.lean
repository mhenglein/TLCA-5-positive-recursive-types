import Problem5.Work.Q001Basis
import Problem5.Work.Q013
import Problem5.Work.Q027NormalTest
import Problem5.Syntax
import Problem5.Positive
import Problem5.Omega
import Problem5.Target
namespace Problem5.Work.Q031FixedObserver
open Q001Basis Q013
open Q027NormalTest
/-- Count the free occurrences of an index, including underneath further lambdas. -/
def occurrences (i : Nat) : Term → Nat
  | .var j => if i = j then 1 else 0
  | .lam b => occurrences (i+1) b
  | .app f u => occurrences i f + occurrences i u
end Problem5.Work.Q031FixedObserver
