import Problem5.Work.Q071ProducerEdges

namespace Problem5.Work.Q071CheckedEdges

open Q043ConsumerSets Q048OpenTails Q071ProducerEdges

def LegalPair (sel low : V → Bool) (v : V) (pair : V × V) : Bool :=
  sel pair.2 && (!low v || low pair.2) && (!sel pair.1 || (!low v && low pair.1))

/-- The kernel checks every listed outgoing pair of a produced and selected head. -/
def Row (out : V → List (V × V)) (prod use sel low : V → Bool) (v : V) : Prop :=
  (use v = true → sel v = true) ∧
  (prod v = true → (out v).length ≤ 1) ∧
  (prod v = true → sel v = true → (out v).all (LegalPair sel low v) = true)

instance (out : V → List (V × V)) (prod use sel low : V → Bool) (v : V) :
    Decidable (Row out prod use sel low v) := by unfold Row; infer_instance

private theorem atMostOne {α : Type} {xs : List α} {x y : α} (n : xs.length ≤ 1) (s : x ∈ xs) (t : y ∈ xs) : x = y := by
  cases xs with
  | nil => simp at s
  | cons a tail =>
    have empty : tail.length = 0 := by simpa using n
    obtain rfl : tail = [] := List.length_eq_zero_iff.mp empty
    simp only [List.mem_singleton] at s t
    exact s.trans t.symm

theorem certificate {V : Type} {out : V → List (V × V)} {prod use sel low : V → Bool}
    {g : List V} {m : Term} {v : V}
    (ann : Annotations (fun i a b => (a,b) ∈ out i) (fun i => prod i) (fun i => use i) g m v)
    (ok : ∀ i, Row out prod use sel low i) :
    ∃ t, Proper [] t ∧ SystemF [] (g.map (fun _ => packageTy 0)) m t := by
  apply typing ann (S := fun v => sel v) (L := fun v => low v)
  · intro i a b x y p ha hb
    exact Prod.mk.inj (atMostOne ((ok i).2.1 p) ha hb)
  · have legal {i a b} (p : prod i = true) (s : sel i = true) (edge : (a,b) ∈ out i) :=
      List.all_eq_true.mp ((ok i).2.2 p s) _ edge
    refine ⟨fun {i} h => (ok i).1 h,?_,?_,?_⟩
    · intro i a b p s edge
      have h := legal p s edge
      simp [LegalPair] at h
      exact h.1.1
    · intro i a b p s lo edge
      have h := legal p s edge
      simp [LegalPair,lo] at h
      exact h.1.2
    · intro i a b p s edge inside
      have h := legal p s edge
      simp [LegalPair,inside] at h
      exact ⟨by simpa using h.2.1,h.2.2⟩

end Problem5.Work.Q071CheckedEdges
