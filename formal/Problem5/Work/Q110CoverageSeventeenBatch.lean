import Problem5.Work.Q110CoverageSeventeen

namespace Problem5.Work.Q110CoverageSeventeen
open Q115ShapeTyping (Shape)
open Q115BucketProof (AllFrom entry)

/-- Splitting the list is an optimization. The kernel checks the entire
concatenation against the original generator by a separate kernel decision. -/
theorem appendChecked {a b : List Shape} (left : a.all p = true) (right : b.all p = true) :
    (a ++ b).all p = true := by rw [List.all_append,left,right]; rfl

theorem bucketOfParts {xs : List Shape} (parts : xs.all (check test k) = true)
    (eq : bodies k i = xs) : bucket test k i = true := by rw [bucket, eq, parts]

private def countFill (d : Nat) : Shape → Nat
  | .var => d
  | .lam b => countFill (d+1) b
  | .app f u => countFill d f * countFill d u

private def batches (k : Nat) (xs : List Shape) : Array (Array Shape) := Id.run do
  let mut out := #[]
  let mut chunk := #[]
  let mut work := 0
  for s in xs do
    let weight := if check (fun _ => false) k s then 1 else countFill k s + 1
    if !chunk.isEmpty && (chunk.size >= 160 || work + weight > 8000) then
      out := out.push chunk
      chunk := #[]
      work := 0
    chunk := chunk.push s
    work := work + weight
  return out.push chunk

private def literal : Shape → Lean.MacroM (Lean.TSyntax `term)
  | .var => `(Shape.var)
  | .lam b => do `(Shape.lam $(← literal b))
  | .app f u => do `(Shape.app $(← literal f) $(← literal u))

private def oneBucket (stem : Lean.Name) (test : Lean.TSyntax `term) (k i : Nat) :
    Lean.MacroM (Array (Lean.TSyntax `command) × Lean.TSyntax `term) := do
  let chunks := batches k (bodies k i)
  let name := Lean.mkIdent stem
  if chunks.size == 1 then
    let decl ← `(theorem $name : bucket $test $(Lean.quote k) $(Lean.quote i) = true := by
      decide +kernel)
    return (#[decl], ← `($name))
  let mut decls := #[]
  let mut proof ← `(True.intro)
  for j in (List.range chunks.size).reverse do
    let shapes ← chunks[j]!.mapM literal
    let xs := Lean.mkIdent (stem.appendAfter ("_shapes" ++ toString j))
    let leaf := Lean.mkIdent (stem.appendAfter ("_part" ++ toString j))
    decls := decls.push (← `(private def $xs : List Shape := [$shapes,*]))
    decls := decls.push (← `(private theorem $leaf :
      List.all $xs (check $test $(Lean.quote k)) = true := by decide +kernel))
    if j+1 == chunks.size then
      proof ← `($leaf)
    else
      proof ← `(appendChecked $leaf $proof)
  let decl ← `(theorem $name : bucket $test $(Lean.quote k) $(Lean.quote i) = true :=
    bucketOfParts $proof (by decide +kernel))
  return (decls.push decl, ← `($name))

macro "certify_seventeen_split " name:ident " using " test:ident " at " k:num "," i:num : command => do
  let (decls, _) ← oneBucket name.getId test k.getNat i.getNat
  return ⟨Lean.mkNullNode (decls.map (·.raw))⟩

macro "certify_seventeen_row " name:ident " using " test:ident " at " k:num : command => do
  let mut decls := #[]
  let mut allProof ← `(True.intro)
  for i in (List.range 16).reverse do
    let (ds, proof) ← oneBucket (name.getId.appendAfter ("_left" ++ toString i)) test k.getNat i
    decls := decls ++ ds
    allProof ← `(And.intro $proof $allProof)
  let decl ← `(theorem $name (i : Nat) (hi : i < 16) : bucket $test $k i = true := by
    have all : AllFrom (fun j => bucket $test $k j = true) 0 16 := $allProof
    exact entry all (Nat.zero_le _) hi)
  return ⟨Lean.mkNullNode ((decls.push decl).map (·.raw))⟩

end Problem5.Work.Q110CoverageSeventeen
