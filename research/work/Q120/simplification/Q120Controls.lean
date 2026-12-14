import Problem5.Work.Q120Data

namespace Problem5.Work.Q120Controls
open Q120Stream Q120Pair Q110Minimum Q115ShapeTyping

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

private def self := Term.lam (.app (.var 0) (.var 0))

-- Intact streams, an omitted case, a surplus case and a mismatched erasure.
example : check [witness, second] (hints% "D D") = true := by decide +kernel
example : check [witness, second] (hints% "D") = false := by decide +kernel
example : check [second] (hints% "D D") = false := by decide +kernel
example : check [Term.identity] (hints% "SLOa") = true := by decide +kernel
example : check [second] (hints% "SLOa") = false := by decide +kernel
example : check [self] (hints% "D") = false := by decide +kernel

-- A signed loop, an illegal merge, the wrong parity, a missing edge and a wrong start.
example : check [self] (hints% "N.1.b0") = true := by decide +kernel
example : check [self] (hints% "Nab0.1.b0") = false := by decide +kernel
example : check [self] (hints% "N.1.b1") = false := by decide +kernel
example : check [self] (hints% "N.1.c0") = false := by decide +kernel
example : check [self] (hints% "N.0.b0") = false := by decide +kernel

-- An omitted nonempty split cannot satisfy the empty-list obligation.
example : Q120Coverage.bodies 6 6 ≠ [] := by decide +kernel

-- Recompute the two winning families without any exported shapes or certificates.
private def first := residual 1 (shape Q110Minimum.core)
private def other := residual 0 (shape second)
example : first.length = 46 ∧ witness ∈ first := by decide +kernel
example : other.length = 15 ∧ second ∈ other := by decide +kernel
example : first.erase witness ≠ first := by decide +kernel
example : other.erase second ≠ other := by decide +kernel

end Problem5.Work.Q120Controls
