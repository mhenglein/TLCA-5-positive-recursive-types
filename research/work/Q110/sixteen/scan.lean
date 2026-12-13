import Problem5.Work.Q110SixteenCuts
import Problem5.Work.Q110OrdinaryEleven

open Problem5 Problem5.Work

private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"

def scan (n : Nat) : IO Unit := do
  let mut total := 0
  let mut early := 0
  let mut ordinary := 0
  for k in (List.range n).reverse do
    for i in [1:n-k-1] do
      for m in Q110Sixteen.bucket n k i do
        total := total + 1
        if Q110FiniteTyping.covered m then
          early := early + 1
        else if Q110OrdinaryEleven.ordinary m then
          ordinary := ordinary + 1
        else
          IO.println ((if Q110SixteenCuts.cut m then "cut " else "keep ") ++ serial m)
    IO.println s!"row {k} {total} {early} {ordinary}"
