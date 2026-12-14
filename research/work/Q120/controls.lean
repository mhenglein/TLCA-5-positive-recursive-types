import Problem5.Work.Q120Hints
import Problem5.Work.Q120Padding

open Problem5 Problem5.Work
open Q120Check Q120Hints Q120Pair

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

private def self := Term.lam (.app (.var 0) (.var 0))

-- The lambda has input site 1. The application is equation 1.
example : cycle self [] 1 [(1,false)] = true := by decide +kernel
example : cycle self [] 1 [(1,true)] = false := by decide +kernel
example : cycle self [] 1 [(2,false)] = false := by decide +kernel
example : cycle self [(0,1,false)] 1 [(1,false)] = false := by decide +kernel
example : cycle self [] 0 [(1,false)] = false := by decide +kernel

-- No supplied odd walk can refute either source witness.
example (s x p) : cycle Q110Minimum.witness s x p ≠ true :=
  fun h => excludes pair.1.1 h pair.1.2.2.1
example (s x p) : cycle second s x p ≠ true :=
  fun h => excludes pair.2.1.1 h pair.2.1.2.2.1
example : checked [second] [.direct] = true := by decide +kernel
example : checked [second] [] = false := by decide +kernel
example : checked [] [.direct] = false := by decide +kernel
example : target self (.cycle [false]) = false := by decide +kernel
example : accepts self .direct = false := by decide +kernel
example : accepts second (.strict (.var 0)) = false := by decide +kernel
example : (Q120Parts.pieces 0 15).length = 43 := by decide +kernel
example : (Q120Parts.pieces 1 14).length = 28 := by decide +kernel
example : (Q120Parts.pieces 0 13).length = 14 := by decide +kernel
example : Q120Coverage.bodies 0 16 = [] := by decide +kernel

-- Recompute both winning shapes independently of the generated lists.
open Q120Kernel (remaining)
open Q115ShapeTyping (shape)

private def firstCases := remaining 1 (shape Q110Minimum.core)
private def otherCases := remaining 0 (shape second)
example : firstCases.length = 46 ∧ Q110Minimum.witness ∈ firstCases := by decide +kernel
example : otherCases.length = 15 ∧ second ∈ otherCases := by decide +kernel
example : firstCases.erase Q110Minimum.witness ≠ firstCases := by decide +kernel
example : otherCases.erase second ≠ otherCases := by decide +kernel
