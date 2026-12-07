import Problem5.Work.Q115ShapeTyping

namespace Problem5.Work.Q115ShapeCover
open Q115ShapeTyping (Shape shape easy)
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)

def size : Shape → Nat
  | .var => 1
  | .lam b => size b + 1
  | .app f u => size f + size u + 1

private theorem sizePos (s : Shape) : 0 < size s := by cases s <;> simp [size]

theorem sizeShape (m : Term) : size (shape m) = nodes m := by
  induction m <;> simp [shape, size, nodes, *]

private def shapes : Nat → Nat → List Shape
  | 0, _ | _+1, 0 => []
  | _+1, 1 => [.var]
  | fuel+1, n+2 =>
    (shapes fuel (n+1)).map Shape.lam ++
      (List.range (n+2)).flatMap fun i =>
        (shapes fuel i).flatMap fun f => (shapes fuel (n+1-i)).map (.app f)

private theorem inShapes (s : Shape) (enough : size s ≤ fuel) : s ∈ shapes fuel (size s) := by
  induction s generalizing fuel with
  | var => cases fuel <;> simp_all [size, shapes]
  | lam b ih =>
    have pos := sizePos b
    cases fuel with
    | zero => simp [size] at enough
    | succ fuel =>
      have smaller : size b ≤ fuel := by simpa [size] using enough
      have mem := ih smaller
      cases k : size b with
      | zero => omega
      | succ k =>
        simp only [size, k, shapes, List.mem_append, List.mem_map]
        exact Or.inl ⟨b, by simpa [k] using mem, rfl⟩
  | app f u hf hu =>
    have pf := sizePos f
    have pu := sizePos u
    cases fuel with
    | zero => simp [size] at enough
    | succ fuel =>
      have h : size f + size u + 1 ≤ fuel + 1 := enough
      obtain ⟨k, hk⟩ : ∃ k, size f + size u = k+1 := ⟨size f + size u - 1, by omega⟩
      change Shape.app f u ∈ shapes (fuel+1) (size f + size u + 1)
      rw [hk]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨size f, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
      refine ⟨f, hf (by omega), List.mem_map.mpr ⟨u, ?_, rfl⟩⟩
      have same : k+1-size f = size u := by omega
      rw [same]
      exact hu (by omega)

private def inhab (d : Nat) : Shape → Bool
  | .var => decide (0 < d)
  | .lam b => inhab (d+1) b
  | .app f u => inhab d f && inhab d u

private theorem inhabitedOf (m : Term) (scope : InScope d m) : inhab d (shape m) = true := by
  induction m generalizing d with
  | var i => change i < d at scope; exact decide_eq_true (by omega)
  | lam _ ih => exact ih scope
  | app _ _ hf hu => exact Bool.and_eq_true_iff.mpr ⟨hf scope.1, hu scope.2⟩

private def fillings (d : Nat) : Shape → (Term → Bool) → Bool
  | .var, test => (List.range d).all (fun i => test (.var i))
  | .lam b, test => fillings (d+1) b (fun t => test (.lam t))
  | .app f u, test => fillings d f (fun l => fillings d u (fun r => test (.app l r)))

private theorem allFillings (m : Term) (scope : InScope d m)
    (checked : fillings d (shape m) test = true) : test m = true := by
  induction m generalizing d test with
  | var i => exact List.all_eq_true.mp checked i (List.mem_range.mpr scope)
  | lam b ih => exact ih scope checked
  | app f u hf hu => exact hu scope.2 (hf scope.1 checked)

/-- Try the whole shape first, then check the in-scope variable assignments. -/
def verified (test : Term → Bool) (s : Shape) : Bool :=
  !inhab 0 s || easy 14 s || fillings 0 s test

theorem verifiedSound (scope : InScope 0 m) (ok : verified test (shape m) = true) :
    Omega.Typable m ∨ test m = true := by
  rcases Bool.or_eq_true_iff.mp ok with early | checked
  · rcases Bool.or_eq_true_iff.mp early with missing | typed
    · have h := inhabitedOf m scope
      simp [h] at missing
    · exact Or.inl (Q115ShapeTyping.easySound scope typed)
  · exact Or.inr (allFillings m scope checked)

private def closeShape : Nat → Shape → Shape
  | 0, s => s
  | n+1, s => closeShape n (.lam s)

/-- The unlabelled shapes for one leading-lambda count and one operator size. -/
def bucketShapes (k left : Nat) : List Shape :=
  if k + left < 13 then
    let right := 13-k-left
    (shapes left left).flatMap fun f => (shapes right right).map fun u => closeShape k (.app f u)
  else []

def bucket (test : Term → Bool) (k left : Nat) : Bool :=
  (bucketShapes k left).all (verified test)

def chunk (test : Term → Bool) (k left start count : Nat) : Bool :=
  (((bucketShapes k left).drop start).take count).all (verified test)

theorem joinChunks (first : chunk test k l start a = true)
    (second : chunk test k l (start+a) b = true) : chunk test k l start (a+b) = true := by
  unfold chunk at *
  rw [List.take_add, List.all_append, List.drop_drop, first, second]
  rfl

theorem bucketOfChunk (h : chunk test k l 0 n = true)
    (enough : (bucketShapes k l).length ≤ n) : bucket test k l = true := by
  simpa only [bucket, chunk, List.drop_zero, List.take_of_length_le enough] using h

def projection (test : Term → Bool) : Bool := verified test (closeShape 13 .var)

private theorem visit (rows : ∀ k l, k < 12 → l < 13 → bucket test k l = true)
    (proj : projection test = true) (s : Shape) (total : k + size s = 14) :
    verified test (closeShape k s) = true := by
  induction s generalizing k with
  | var =>
    have h : k = 13 := by simp only [size] at total; omega
    exact h ▸ proj
  | lam b ih => exact ih (k := k+1) (by simp only [size] at total; omega)
  | app f u _ _ =>
    have pf := sizePos f
    have pu := sizePos u
    simp only [size] at total
    have good : k + size f < 13 := by omega
    have row := rows k (size f) (by omega) (by omega)
    apply List.all_eq_true.mp row (closeShape k (.app f u))
    simp only [bucketShapes, if_pos good, List.mem_flatMap, List.mem_map]
    refine ⟨f, inShapes f (Nat.le_refl _), u, ?_, rfl⟩
    have right : 13-k-size f = size u := by omega
    rw [right]
    exact inShapes u (Nat.le_refl _)

/-- The buckets include every closed fourteen-node term. -/
theorem allFourteen (rows : ∀ k l, k < 12 → l < 13 → bucket test k l = true)
    (proj : projection test = true) (m : Term) (scope : InScope 0 m) (sz : nodes m = 14) :
    Omega.Typable m ∨ test m = true := by
  have h : 0 + size (shape m) = 14 := by simpa [sizeShape] using sz
  exact verifiedSound scope (visit rows proj (shape m) h)

end Problem5.Work.Q115ShapeCover
