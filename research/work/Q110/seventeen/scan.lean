import Problem5.Work.Q110SixteenCuts
import Problem5.Work.Q110Spine
import Problem5.Work.Q110OrdinaryEleven

open Problem5 Problem5.Work Q110Sixteen

private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"

/-- If the right side is one variable, its operator must be an application.
    Split that application first, retaining the original operator order. -/
private def applied (k n : Nat) : List Term :=
  (List.range (n-1)).flatMap fun i =>
    if i < 4 then [] else
    let fs := functions k i
    if fs.isEmpty then [] else
    let us := arguments k (n-1-i)
    fs.flatMap fun f => (us.filter (pair f)).map (.app f)

def main (args : List String) : IO Unit := do
  let [size] := args | throw (IO.userError "size required")
  let some n := size.toNat? | throw (IO.userError "natural size required")
  if n != 16 && n != 17 then throw (IO.userError "expected size 16 or 17")
  for k in (List.range n).reverse do
    let mut total := 0
    let mut early := 0
    let mut ordinary := 0
    let mut cuts := 0
    let mut spine := 0
    for i in [4:n-k-1] do
      let j := n-k-1-i
      if j == 1 && k == 0 then continue
      let fs := if j == 1 then applied k i else functions k i
      if fs.isEmpty then continue
      let us := arguments k j
      for f in fs do
        for u in us do
          if !pair f u then continue
          let m := Q001Basis.closeTerm k (.app f u)
          total := total + 1
          if Q110FiniteTyping.covered m then early := early + 1
          else if Q110OrdinaryEleven.ordinary m then ordinary := ordinary + 1
          else if Q110SixteenCuts.cut m then cuts := cuts + 1
          else if Q110Spine.forbidden m then spine := spine + 1
          else IO.println (serial m)
    IO.println s!"row {k} {total} {early} {ordinary} {cuts} {spine}"
