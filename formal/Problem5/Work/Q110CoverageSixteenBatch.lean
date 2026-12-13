import Problem5.Work.Q110CoverageSixteen

namespace Problem5.Work.Q110CoverageSixteen
open Q115ShapeTyping (Shape)
open Q115BucketProof (AllFrom entry)

def chunk (test : Term → Bool) (k i start count : Nat) : Bool :=
  (((bodies k i).drop start).take count).all (check test k)

theorem joinChunks (first : chunk test k i start a = true)
    (second : chunk test k i (start+a) b = true) : chunk test k i start (a+b) = true := by
  unfold chunk at *
  rw [List.take_add, List.all_append, List.drop_drop, first, second]
  rfl

theorem bucketOfChunk (h : chunk test k i 0 count = true)
    (enough : (bodies k i).length ≤ count) : bucket test k i = true := by
  simpa only [bucket, chunk, List.drop_zero, List.take_of_length_le enough] using h

private def countFill (d : Nat) : Shape → Nat
  | .var => d
  | .lam b => countFill (d+1) b
  | .app f u => countFill d f * countFill d u

/-- Partition sizes affect only the time and memory used to check a proof. -/
private def batches (k : Nat) (xs : List Shape) : Array Nat := Id.run do
  let mut out := #[]
  let mut length := 0
  let mut work := 0
  for shape in xs do
    let labels := countFill k shape
    let weight := if labels == 0 || check (fun _ => false) k shape then 1 else labels+1
    if length > 0 && (length >= 180 || work + weight > 1500) then
      out := out.push length
      length := 0
      work := 0
    length := length + 1
    work := work + weight
  return out.push length

private def oneBucket (stem : Lean.Name) (test : Lean.TSyntax `term) (k l : Nat) :
    Lean.MacroM (Array (Lean.TSyntax `command) × Lean.TSyntax `term) := do
  let lengths := batches k (bodies k l)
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
    bucketOfChunk (count := $(Lean.quote remaining)) $proof (by decide +kernel))
  return (decls.push decl, ← `($name))

/-- Generate the fifteen operator-size certificates for one leading-lambda count. -/
macro "certify_sixteen_row " name:ident " using " test:ident " at " k:num : command => do
  let mut decls := #[]
  let mut allProof ← `(True.intro)
  for l in (List.range 15).reverse do
    let (ds, proof) ← oneBucket (name.getId.appendAfter ("_left" ++ toString l)) test k.getNat l
    decls := decls ++ ds
    allProof ← `(And.intro $proof $allProof)
  let decl ← `(theorem $name (i : Nat) (hi : i < 15) : bucket $test $k i = true := by
    have all : AllFrom (fun j => bucket $test $k j = true) 0 15 := $allProof
    exact entry all (Nat.zero_le _) hi)
  return ⟨Lean.mkNullNode ((decls.push decl).map (·.raw))⟩

end Problem5.Work.Q110CoverageSixteen
