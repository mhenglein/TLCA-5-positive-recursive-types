import Problem5.Work.Q110FiniteTyping
import Problem5.Work.Q110OrdinaryEleven

open Problem5 Problem5.Work
open Q110FiniteTyping (termsAt covered)
open Q110OrdinaryEleven (ordinary)

/-- Restore the outer lambdas after enumerating the first application's operands. -/
private def closeN : Nat → Term → Term
  | 0, m => m
  | n+1, m => closeN n (.lam m)

private def serial : Term → String
  | .var i => toString i
  | .lam b => "[\"lam\"," ++ serial b ++ "]"
  | .app f u => "[\"app\"," ++ serial f ++ "," ++ serial u ++ "]"

private def tally (counts : Nat × Nat × Nat) (m : Term) : IO (Nat × Nat × Nat) := do
  let (total, easy, other) := counts
  if covered m then return (total+1,easy+1,other)
  if ordinary m then return (total+1,easy,other+1)
  IO.println (serial m)
  return (total+1,easy,other)

/-- Visit the closed raw terms in the same order as Q110FiniteTyping.termsAt. -/
def scan (n : Nat) : IO Unit := do
  let mut counts := (0,0,0)
  for i in List.range (n-1) do
    counts ← tally counts (closeN (n-1) (.var i))
  for k in (List.range (n-2)).reverse do
    for left in [1:n-k-1] do
      let fs := termsAt k left
      if !fs.isEmpty then
        let us := termsAt k (n-k-left-1)
        for f in fs do
          for u in us do
            counts ← tally counts (closeN k (.app f u))
    IO.println ("row " ++ toString k ++ " " ++ toString counts)
  IO.println ("total " ++ toString counts)
