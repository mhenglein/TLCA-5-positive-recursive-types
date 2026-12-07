import Problem5.Work.Q115ShapeCover
import Lean

namespace Problem5.Work.Q115BucketProof
open Q115ShapeTyping (Shape easy)
open Q115ShapeCover (bucketShapes chunk bucket joinChunks bucketOfChunk)

def AllFrom (p : Nat → Prop) (start : Nat) : Nat → Prop
  | 0 => True
  | n+1 => p start ∧ AllFrom p (start+1) n

theorem entry (h : AllFrom p start count) (lo : start ≤ i) (hi : i < start+count) : p i := by
  induction count generalizing start with
  | zero => omega
  | succ n ih =>
    obtain ⟨first, rest⟩ := h
    by_cases eq : i = start
    · exact eq ▸ first
    · exact ih rest (by omega) (by omega)

private def countFill (d : Nat) : Shape → Nat
  | .var => d
  | .lam b => countFill (d+1) b
  | .app f u => countFill d f * countFill d u

/-- Partition sizes affect only the time and memory used to check a proof. -/
private def batches (xs : List Shape) : Array Nat := Id.run do
  let mut out := #[]
  let mut length := 0
  let mut work := 0
  for shape in xs do
    let labels := countFill 0 shape
    let weight := if labels == 0 || easy 14 shape then 1 else labels+1
    if length > 0 && (length >= 180 || work + weight > 1400) then
      out := out.push length
      length := 0
      work := 0
    length := length + 1
    work := work + weight
  return out.push length

private def oneBucket (stem : Lean.Name) (test : Lean.TSyntax `term) (k l : Nat) :
    Lean.MacroM (Array (Lean.TSyntax `command) × Lean.TSyntax `term) := do
  let lengths := batches (bucketShapes k l)
  let mut decls := #[]
  let mut pieces : Array (Nat × Nat × Lean.TSyntax `term) := #[]
  let mut start := 0
  for n in lengths do
    let leaf := Lean.mkIdent (stem.appendAfter ("_from" ++ toString start))
    let decl ← `(private theorem $leaf :
        chunk $test $(Lean.quote k) $(Lean.quote l) $(Lean.quote start) $(Lean.quote n) = true := by
          decide +kernel)
    decls := decls.push decl
    pieces := pieces.push (start, n, ← `($leaf))
    start := start+n
  let mut remaining := 0
  let mut proof : Lean.TSyntax `term ← `(True.intro)
  for (offset, n, leaf) in pieces.reverse do
    if remaining == 0 then
      proof := leaf
    else
      proof ← `(joinChunks (start := $(Lean.quote offset)) (a := $(Lean.quote n))
        (b := $(Lean.quote remaining)) $leaf $proof)
    remaining := remaining+n
  let name := Lean.mkIdent stem
  let decl ← `(private theorem $name : bucket $test $(Lean.quote k) $(Lean.quote l) = true :=
    bucketOfChunk (n := $(Lean.quote remaining)) $proof (by decide +kernel))
  return (decls.push decl, ← `($name))

/-- Generate the thirteen operator-size certificates for one leading-lambda count. -/
macro "certify_shape_row " name:ident " using " test:ident " at " k:num : command => do
  let mut decls := #[]
  let mut allProof ← `(True.intro)
  for l in (List.range 13).reverse do
    let (ds, proof) ← oneBucket (name.getId.appendAfter ("_left" ++ toString l)) test k.getNat l
    decls := decls ++ ds
    allProof ← `(And.intro $proof $allProof)
  let decl ← `(theorem $name (i : Nat) (hi : i < 13) : bucket $test $k i = true := by
    have all : AllFrom (fun j => bucket $test $k j = true) 0 13 := $allProof
    exact entry all (Nat.zero_le _) hi)
  return ⟨Lean.mkNullNode ((decls.push decl).map (·.raw))⟩

end Problem5.Work.Q115BucketProof
