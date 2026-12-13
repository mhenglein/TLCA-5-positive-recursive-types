import Problem5.Work.Q118CoverageBatch

namespace Problem5.Work.Q118Zero
open Q115ShapeTyping (Shape)
open Q118CoverageShapes (bucket bucketShapes verified)
open Q115BucketProof (AllFrom entry)
open Lean (mkIdent mkPrivateNameCore)

local macro "q115%" id:ident : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q115ShapeCover
    (`Problem5.Work.Q115ShapeCover ++ id.getId))

private abbrev inhab := q115% inhab

private theorem emptySide (h : inhab 0 s = false) : verified test s = true := by
  simp [verified, h]

/-- With no enclosing lambda, a one-node operand has no in-scope assignment. -/
theorem left (test : Term → Bool) : bucket test 14 0 1 = true := by
  apply List.all_eq_true.mpr
  intro s inside
  rw [bucketShapes, if_pos (by decide)] at inside
  obtain ⟨f,hf,rest⟩ := List.mem_flatMap.mp inside
  change f ∈ [Shape.var] at hf
  obtain rfl := List.mem_singleton.mp hf
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp rest
  exact emptySide rfl

theorem right (test : Term → Bool) : bucket test 14 0 13 = true := by
  apply List.all_eq_true.mpr
  intro s inside
  rw [bucketShapes, if_pos (by decide)] at inside
  obtain ⟨f,_,rest⟩ := List.mem_flatMap.mp inside
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp rest
  change u ∈ [Shape.var] at hu
  obtain rfl := List.mem_singleton.mp hu
  apply emptySide
  change (inhab 0 f && false) = false
  simp

local macro "oneBucket%" : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q118CoverageBatch
    `Problem5.Work.Q118CoverageBatch.oneBucket)

macro "certify_zero_row " name:ident " using " test:ident : command => do
  let mut decls := #[]
  let mut allProof ← `(True.intro)
  for i in (List.range 14).reverse do
    if i == 1 then
      allProof ← `(And.intro (left $test) $allProof)
    else if i == 13 then
      allProof ← `(And.intro (right $test) $allProof)
    else
      let (ds, proof) ← oneBucket% (name.getId.appendAfter ("_left" ++ toString i)) test 0 i
      decls := decls ++ ds
      allProof ← `(And.intro $proof $allProof)
  let decl ← `(theorem $name (i : Nat) (hi : i < 14) : bucket $test 14 0 i = true := by
    have all : AllFrom (fun j => bucket $test 14 0 j = true) 0 14 := $allProof
    exact entry all (Nat.zero_le _) hi)
  return ⟨Lean.mkNullNode ((decls.push decl).map (·.raw))⟩

end Problem5.Work.Q118Zero
