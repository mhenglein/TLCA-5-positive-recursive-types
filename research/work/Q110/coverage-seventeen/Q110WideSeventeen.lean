import Problem5.Work.Q110CoverageSeventeenBatch

namespace Problem5.Work.Q110CoverageSeventeen
open Q115ShapeTyping (Shape)

local macro "old%" id:ident : term => do
  let base := `Problem5.Work.Q110CoverageSeventeen
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))
local macro "batch%" id:ident : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore `Problem5.Work.Q110CoverageSeventeenBatch
    (`Problem5.Work.Q110CoverageSeventeen ++ id.getId))

private abbrev gen := old% shapes
private abbrev valid := old% viable
private abbrev groups := batch% batches
private abbrev syntaxOf := batch% literal

/-- Separate lambdas and each possible left child size at the top
of the fourteen-node operator. These are the clauses of shapes 14 14. -/
private def ops : Nat → List Shape
  | 0 => (gen 13 13).map Shape.lam
  | i+1 => (gen 13 i).flatMap fun f => (gen 13 (13-i)).map (.app f)

private def expand (k : Nat) (ss : List Shape) : List Shape :=
  let j := 16-k-14
  let fs := ss.filter fun f => valid true f &&
    match f with
    | .var => false
    | .lam _ => decide (1 < j)
    | .app _ _ => true
  fs.flatMap fun f => ((gen j j).filter (valid true)).map (.app f)

def piece (k i : Nat) := expand k (ops i)

private theorem dist (k : Nat) (a b : List Shape) :
    expand k (a ++ b) = expand k a ++ expand k b := by
  simp only [expand,List.filter_append,List.flatMap_append]

theorem wide (bound : k < 2)
    (all : ∀ i, i < 15 → (piece k i).all (check test k) = true) :
    bucket test k 14 = true := by
  have eq : bodies k 14 = expand k (gen 14 14) := by
    unfold bodies
    rw [if_pos (by omega)]
    rfl
  have shapes : gen 14 14 = ops 0 ++ ((List.range 14).map Nat.succ).flatMap ops := by
    rw [List.flatMap_map]
    rfl
  have aux (xs : List Nat) (h : ∀ i ∈ xs, i < 15) :
      (expand k (xs.flatMap ops)).all (check test k) = true := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,dist]
      exact appendChecked (all i (h i (by simp))) (ih fun j hj => h j (by simp [hj]))
  rw [bucket,eq,shapes,dist]
  apply appendChecked (all 0 (by decide))
  apply aux
  simp only [List.mem_map,List.mem_range]
  rintro i ⟨j,hj,rfl⟩
  omega

theorem partOfGroups {xs : List Shape} (parts : xs.all (check test k) = true)
    (eq : piece k i = xs) : (piece k i).all (check test k) = true := by rw [eq,parts]

private def onePiece (stem : Lean.Name) (test : Lean.TSyntax `term) (k i : Nat) :
    Lean.MacroM (Array (Lean.TSyntax `command) × Lean.TSyntax `term) := do
  let chunks := groups k (piece k i)
  let name := Lean.mkIdent stem
  if chunks.size == 1 then
    let decl ← `(theorem $name : (piece $(Lean.quote k) $(Lean.quote i)).all (check $test $(Lean.quote k)) = true := by
      decide +kernel)
    return (#[decl], ← `($name))
  let mut decls := #[]
  let mut proof ← `(True.intro)
  for j in (List.range chunks.size).reverse do
    let shapes ← chunks[j]!.mapM syntaxOf
    let xs := Lean.mkIdent (stem.appendAfter ("_shapes" ++ toString j))
    let leaf := Lean.mkIdent (stem.appendAfter ("_part" ++ toString j))
    decls := decls.push (← `(private def $xs : List Shape := [$shapes,*]))
    decls := decls.push (← `(private theorem $leaf :
      List.all $xs (check $test $(Lean.quote k)) = true := by decide +kernel))
    if j+1 == chunks.size then
      proof ← `($leaf)
    else
      proof ← `(appendChecked $leaf $proof)
  let decl ← `(theorem $name : (piece $(Lean.quote k) $(Lean.quote i)).all (check $test $(Lean.quote k)) = true :=
    partOfGroups $proof (by decide +kernel))
  return (decls.push decl, ← `($name))

macro "certify_wide " name:ident " using " test:ident " at " k:num : command => do
  let mut decls := #[]
  let mut allProof ← `(True.intro)
  for i in (List.range 15).reverse do
    let (ds, proof) ← onePiece (name.getId.appendAfter ("_piece" ++ toString i)) test k.getNat i
    decls := decls ++ ds
    allProof ← `(And.intro $proof $allProof)
  let decl ← `(theorem $name : bucket $test $k 14 = true := by
    have all : Q115BucketProof.AllFrom (fun j => (piece $k j).all (check $test $k) = true) 0 15 :=
      $allProof
    exact wide (by decide) (fun i hi => Q115BucketProof.entry all (Nat.zero_le _) hi))
  return ⟨Lean.mkNullNode ((decls.push decl).map (·.raw))⟩

end Problem5.Work.Q110CoverageSeventeen
