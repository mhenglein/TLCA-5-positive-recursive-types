import Problem5.Work.Q118CoverageDepth
import Problem5.Work.Q115BucketProof

namespace Problem5.Work.Q118CoverageShapes
open Q115ShapeTyping (Shape shape)
open Q115ShapeCover (size sizeShape)
open Q118CoverageDepth (depth depthSound)
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110FiniteTyping (covered)
open Lean (mkIdent mkPrivateNameCore)

/- Reuse the two size-independent enumerators and their proofs. -/
local macro "fromQ115%" id:ident : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q115ShapeCover
    (`Problem5.Work.Q115ShapeCover ++ id.getId))

private abbrev shapes := fromQ115% shapes
private abbrev fillings := fromQ115% fillings
private abbrev closeShape := fromQ115% closeShape
private abbrev inhab := fromQ115% inhab

def verified (test : Term → Bool) (s : Shape) : Bool :=
  (depth 0 s).isSome || !inhab 0 s || fillings 0 s test

theorem verifiedSound (scope : InScope 0 m) (ok : verified test (shape m) = true) :
    covered m = true ∨ test m = true := by
  rcases Bool.or_eq_true_iff.mp ok with early | checked
  · rcases Bool.or_eq_true_iff.mp early with hit | empty
    · exact Or.inl (depthSound scope hit)
    · have h : inhab 0 (shape m) = true := (fromQ115% inhabitedOf) m scope
      simp [h] at empty
  · exact Or.inr ((fromQ115% allFillings) m scope checked)

/-- Total size is n+1. A first application leaves n-k nodes for its operands. -/
def bucketShapes (n k left : Nat) : List Shape :=
  if k + left < n then
    let right := n-k-left
    (shapes left left).flatMap fun f => (shapes right right).map fun u => closeShape k (.app f u)
  else []

def bucket (test : Term → Bool) (n k left : Nat) : Bool :=
  (bucketShapes n k left).all (verified test)

def chunk (test : Term → Bool) (n k left start count : Nat) : Bool :=
  (((bucketShapes n k left).drop start).take count).all (verified test)

theorem joinChunks (first : chunk test n k l start a = true)
    (second : chunk test n k l (start+a) b = true) : chunk test n k l start (a+b) = true := by
  unfold chunk at *
  rw [List.take_add, List.all_append, List.drop_drop, first, second]
  rfl

theorem bucketOfChunk (h : chunk test n k l 0 count = true)
    (enough : (bucketShapes n k l).length ≤ count) : bucket test n k l = true := by
  simpa only [bucket, chunk, List.drop_zero, List.take_of_length_le enough] using h

def projection (test : Term → Bool) (n : Nat) : Bool := verified test (closeShape n .var)

private theorem visit (rows : ∀ k l, k+1 < n → l < n → bucket test n k l = true)
    (proj : projection test n = true) (s : Shape) (total : k + size s = n+1) :
    verified test (closeShape k s) = true := by
  induction s generalizing k with
  | var =>
    have h : k = n := by simp only [size] at total; omega
    exact h ▸ proj
  | lam b ih => exact ih (k := k+1) (by simp only [size] at total; omega)
  | app f u _ _ =>
    have pf : 0 < size f := (fromQ115% sizePos) f
    have pu : 0 < size u := (fromQ115% sizePos) u
    simp only [size] at total
    have good : k + size f < n := by omega
    have row := rows k (size f) (by omega) (by omega)
    apply List.all_eq_true.mp row (closeShape k (.app f u))
    simp only [bucketShapes, if_pos good, List.mem_flatMap, List.mem_map]
    refine ⟨f, (fromQ115% inShapes) f (Nat.le_refl _), u, ?_, rfl⟩
    have right : n-k-size f = size u := by omega
    rw [right]
    exact (fromQ115% inShapes) u (Nat.le_refl _)

theorem exhaust (rows : ∀ k l, k+1 < n → l < n → bucket test n k l = true)
    (proj : projection test n = true) (m : Term) (scope : InScope 0 m) (sz : nodes m = n+1) :
    covered m = true ∨ test m = true := by
  have h : 0 + size (shape m) = n+1 := by simpa [sizeShape] using sz
  exact verifiedSound scope (visit rows proj (shape m) h)

end Problem5.Work.Q118CoverageShapes
