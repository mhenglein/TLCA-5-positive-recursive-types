import Problem5.Work.Scope

open Problem5 Problem5.Work

private def word : Term → String
  | .var i => String.singleton (Char.ofNat (97 + i))
  | .lam b => "L" ++ word b
  | .app f a => "A" ++ word f ++ word a

/-- For testing only. Neither enumeration nor its printed codes are
    assumptions of the exclusion proof. -/
def main : IO Unit := do
  IO.println (word Q110Double.witness)
  for u in Q110FiniteTyping.termsAt 0 11 do
    IO.println (word (Q120Identity19.subject u))
