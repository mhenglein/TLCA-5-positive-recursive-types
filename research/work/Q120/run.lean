import Problem5.Work.Q120Check

open Problem5 Problem5.Work Q120Coverage Q120Check
open Q115SystemFCert (Certificate)
open Omega (Ty)

/- This reader only supplies data. The soundness theorem allows arbitrary evidence. -/
private def index (c : Char) : Option Nat :=
  if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat) else none

private def ty : Nat → List Char → Option (Ty × List Char)
  | 0, _ | _, [] => none
  | n+1, c::cs => do
    match c with
    | 'O' => return (.all .star (.var 0), cs)
    | 'R' =>
      let (a,cs) ← ty n cs
      let (b,cs) ← ty n cs
      return (.arr a b,cs)
    | 'U' =>
      let (a,cs) ← ty n cs
      return (.all .star a,cs)
    | _ => return (.var (← index c),cs)

private def cert : Nat → List Char → Option (Certificate × List Char)
  | 0, _ | _, [] => none
  | n+1, c::cs => do
    match c with
    | 'L' =>
      let (a,cs) ← ty n cs
      let (b,cs) ← cert n cs
      return (.lam a b,cs)
    | 'G' =>
      let (f,cs) ← cert n cs
      return (.gen f,cs)
    | 'I' =>
      let (f,cs) ← cert n cs
      let (a,cs) ← ty n cs
      return (.inst f a,cs)
    | 'A' =>
      let (f,cs) ← cert n cs
      let (u,cs) ← cert n cs
      return (.app f u,cs)
    | _ => return (.var (← index c),cs)

private def decode (s : String) : Option Evidence := do
  match s.toList with
  | 'N' :: bs =>
    guard (bs.all fun b => b == '0' || b == '1')
    return .cycle (bs.map (· == '1'))
  | 'S' :: cs =>
    let (c,[]) ← cert cs.length cs | none
    return .strict c
  | ['U'] => return .unary
  | ['D'] => return .direct
  | _ => none

private def read (dir : System.FilePath) (k i : Nat) : IO (List Evidence) := do
  let lines ← IO.FS.lines (dir / s!"{k}-{i}")
  let mut es := []
  for line in lines do
    let some e := decode line | throw (IO.userError s!"invalid evidence in {k}-{i}")
    es := e :: es
  return es.reverse

private def one (dir : System.FilePath) (k i : Nat) : IO Unit := do
  let es ← read dir k i
  let ms := bucket k i
  unless checked ms es do
    for t in ms, e in es, j in [:ms.length] do
      unless accepts t e do throw (IO.userError s!"failed {k}-{i} at offset {j} for {repr t}")
    throw (IO.userError s!"length mismatch at {k}-{i}, {ms.length} terms and {es.length} certificates")
  IO.println s!"PASS {k}-{i} ({ms.length})"

def main (args : List String) : IO Unit := do
  match args with
  | [dir,k,i] => one dir k.toNat! i.toNat!
  | [dir] =>
    let mut data := #[]
    let mut count := 0
    for k in [:11] do
      let mut row := #[]
      for i in [:16] do
        let es ← read dir k i
        count := count + es.length
        row := row.push es
      data := data.push row
    IO.println s!"Loaded {count} certificates for 176 splits"
    (← IO.getStdout).flush
    let input := fun k i => (data[k]?.getD #[])[i]?.getD []
    unless sweep input do throw (IO.userError "finite sweep failed")
    IO.println "PASS Q120Check.sweep"
  | _ => throw (IO.userError "expected certificate directory and optionally k i")
