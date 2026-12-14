import Problem5.Work.Q120Kernel

namespace Problem5.Work.Q120Parts
open Q120Kernel (Done appendDone)
open Q120Coverage (bodies)
open Q115ShapeTyping (Shape)
open Q115BucketProof (AllFrom entry)

local macro "read%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev shapes := read% Q115ShapeCover shapes
private abbrev viable := read% Q110CoverageSeventeen viable

/-- Further split long operators at their leading lambdas, with one
application group per possible left size. Keep all empty groups. -/
private def parts : Nat → Nat → Nat → List (List Shape)
  | fuel+1, n+2, d+1 =>
    (parts fuel (n+1) d).map (List.map Shape.lam) ++
    (List.range (n+2)).map fun i =>
      (shapes fuel i).flatMap fun f => (shapes fuel (n+1-i)).map (.app f)
  | fuel, n, _ => [shapes fuel n]

private theorem whole (d fuel n : Nat) : (parts fuel n d).flatten = shapes fuel n := by
  induction d generalizing n fuel with
  | zero =>
    cases fuel with
    | zero => simp [parts]
    | succ =>
      match n with
      | 0 | 1 | _+2 => simp [parts]
  | succ d ih =>
    cases fuel with
    | zero => simp [parts]
    | succ fuel =>
      match n with
      | 0 | 1 => simp [parts]
      | n+2 =>
        rw [parts,List.flatten_append,← List.map_flatten,ih]
        rfl

private def combine (j : Nat) (ss : List Shape) : List Shape :=
  let fs := ss.filter fun f => viable true f &&
    match f with
    | .var => false
    | .lam _ => decide (1 < j)
    | .app _ _ => true
  let us := (shapes j j).filter (viable true)
  fs.flatMap fun f => us.map (.app f)

def pieces (k i : Nat) : List (List Shape) :=
  if 6 ≤ i ∧ k+i < 17 ∧ (0 < k ∨ k+i+1 < 17) then
    (parts i i (i-12)).map (combine (17-k-i))
  else [[]]

def piece (k i p : Nat) : List Shape := (pieces k i)[p]?.getD []

private theorem joined (j : Nat) (xss : List (List Shape)) :
    (xss.map (combine j)).flatten = combine j xss.flatten := by
  induction xss with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,ih]
    simp only [combine,List.filter_append,List.flatMap_append]

theorem same (k i : Nat) : (pieces k i).flatten = bodies k i := by
  rw [pieces,bodies]
  split
  · rw [joined,whole]; rfl
  · rfl

theorem conclude (len : (pieces k i).length = n)
    (all : AllFrom (fun j => Done k (piece k i j)) 0 n) : Done k (bodies k i) := by
  rw [← same]
  suffices (∀ x ∈ pieces k i, Done k x) → Done k (pieces k i).flatten by
    apply this
    intro x mem
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
    have hit := entry all (i := j) (Nat.zero_le _) (by omega)
    simpa [piece,List.getElem?_eq_getElem hj,eq] using hit
  generalize pieces k i = xss
  induction xss with
  | nil => exact fun _ => Q120Kernel.nil
  | cons a as ih =>
    intro h
    exact appendDone (h a (List.mem_cons_self)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

def Lists (k : Nat) (ss : List Shape) (ms : List Term) :=
  ss.flatMap (Q120Kernel.remaining k) = ms

theorem appendLists (x : Lists k a u) (y : Lists k b v) : Lists k (a ++ b) (u ++ v) := by
  rw [Lists,List.flatMap_append,show _ = _ from x,show _ = _ from y]

end Problem5.Work.Q120Parts
