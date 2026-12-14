import Problem5.Work.Q120Parts

open Problem5 Problem5.Work
open Q115ShapeTyping (Shape)
open Q120Kernel (remaining uniform)
open Q120Parts (pieces)

local macro "read%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private def pat : Shape → String
  | .var => "v"
  | .lam b => "L" ++ pat b
  | .app f u => "A" ++ pat f ++ pat u

private def term : Term → String
  | .var i => String.singleton (Char.ofNat (97+i))
  | .lam b => "L" ++ term b
  | .app f u => "A" ++ term f ++ term u

/-- Export proposals for small kernel decisions. The third field on a
shape line is the list of terms. The workload estimate is only for grouping. -/
def main : IO Unit := do
  for k in (List.range 11).reverse do
    for i in [:16] do
      let groups := pieces k i
      IO.println s!"bucket {k} {i} {groups.length}"
      for group in groups, p in [:groups.length] do
        IO.println s!"piece {p} {group.length}"
        for s in group do
          let light := uniform ((read% Q115ShapeCover closeShape) k s)
          let n := if light then 0 else ((read% Q120Coverage surface) k false s).length
          let ts := remaining k s
          IO.println s!"{pat s} {n} {String.intercalate " " (ts.map term)}"
      (← IO.getStdout).flush
