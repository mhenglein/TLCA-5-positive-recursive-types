import Problem5.Work.Q110CoverageSixteenBatch

namespace Problem5.Work.Q110CoverageSixteen
open Q115ShapeTyping (Shape)
open Q115BucketProof (AllFrom entry)
open Lean (mkIdent mkPrivateNameCore)

/-- At size two the only operator is a lambda with a variable body.
At size three a variable-headed application fails potential, leaving
two lambdas and a variable. Neither operator can duplicate its input. -/
theorem shortOperator (test : Term → Bool) (k i : Nat)
    (small : k ≤ 2) (left : i = 2 ∨ i = 3) : bucket test k i = true := by
  apply List.all_eq_true.mpr
  intro s inside
  rw [bodies, if_pos (by omega)] at inside
  obtain ⟨f,hf,rest⟩ := List.mem_flatMap.mp inside
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp rest
  apply Bool.or_eq_true_iff.mpr
  right
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases left with rfl | rfl <;> rcases casesK with rfl | rfl | rfl
  all_goals
    first
    | change f ∈ [Shape.lam .var] at hf
    | change f ∈ [Shape.lam (.lam .var)] at hf
    obtain rfl := List.mem_singleton.mp hf
    rfl

local macro "inhab%" : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q115ShapeCover
    `Problem5.Work.Q115ShapeCover.inhab)

/-- A bare argument cannot be closed without any prefix. -/
theorem bareArgument (test : Term → Bool) : bucket test 0 14 = true := by
  apply List.all_eq_true.mpr
  intro s inside
  rw [bodies, if_pos (by decide)] at inside
  obtain ⟨f,_,rest⟩ := List.mem_flatMap.mp inside
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp rest
  change u ∈ [Shape.var] at hu
  obtain rfl := List.mem_singleton.mp hu
  have empty : inhab% 0 (.app f .var) = false := by
    change (inhab% 0 f && false) = false
    simp
  simp [check, empty]

local macro "oneBucket%" : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q110CoverageSixteenBatch
    `Problem5.Work.Q110CoverageSixteen.oneBucket)

macro "certify_boundary_row " name:ident " using " test:ident " at " k:num : command => do
  let mut decls := #[]
  let mut allProof ← `(True.intro)
  for l in (List.range 15).reverse do
    if l == 2 || l == 3 then
      allProof ← `(And.intro (shortOperator $test $k $(Lean.quote l) (by decide) (by decide)) $allProof)
    else if k.getNat == 0 && l == 14 then
      allProof ← `(And.intro (bareArgument $test) $allProof)
    else
      let (ds, proof) ← oneBucket% (name.getId.appendAfter ("_left" ++ toString l)) test k.getNat l
      decls := decls ++ ds
      allProof ← `(And.intro $proof $allProof)
  let decl ← `(theorem $name (i : Nat) (hi : i < 15) : bucket $test $k i = true := by
    have all : AllFrom (fun j => bucket $test $k j = true) 0 15 := $allProof
    exact entry all (Nat.zero_le _) hi)
  return ⟨Lean.mkNullNode ((decls.push decl).map (·.raw))⟩

end Problem5.Work.Q110CoverageSixteen
