import Problem5.Work.Q071ProducerEdges

namespace Problem5.Work.Q068Height

open Problem5
open Q071ProducerEdges
open Classical
noncomputable section

/-! A path through selected producer outputs has zero cost.  A conflicting
    lambda input has positive cost.  The rank below is the highest of the two
    conflict heads reachable by zero-cost paths. -/

theorem Through.trans
    (left : Through edge prod sel i j) (right : Through edge prod sel j k) :
    Through edge prod sel i k := by
  induction left with
  | refl => exact right
  | next made selected hit _ ih => exact .next made selected hit (ih right)

structure TwoHeads {V : Type} (edge : V → V → V → Prop)
    (prod use : V → Prop) (p q : V) : Prop where
  distinct : p ≠ q
  pConflict : ∃ a b, ConflictAt edge prod (Need edge prod use) p a b
  qConflict : ∃ a b, ConflictAt edge prod (Need edge prod use) q a b
  covers : ∀ {i a b},
    ConflictAt edge prod (Need edge prod use) i a b → i = p ∨ i = q
  noSelf : ∀ {i}, ¬Link edge prod (Need edge prod use) i i
  forward : Link edge prod (Need edge prod use) p q
  noReverse : ¬Link edge prod (Need edge prod use) q p

noncomputable def rank {V : Type} (edge : V → V → V → Prop)
    (prod use : V → Prop) (p q : V) (v : V) : Nat :=
  if Through edge prod (Need edge prod use) v p then 2
  else if Through edge prod (Need edge prod use) v q then 1
  else 0

structure Grading {V : Type} (edge : V → V → V → Prop)
    (prod use : V → Prop) (level : V → Nat) : Prop where
  bounded : ∀ v, level v ≤ 2
  output : ∀ {v a b}, prod v → Need edge prod use v → edge v a b →
    level b ≤ level v
  input : ∀ {v a b},
    ConflictAt edge prod (Need edge prod use) v a b → level a < level v

private theorem throughRank (grade : Grading edge prod use level)
    (path : Through edge prod (Need edge prod use) i j) :
    level j ≤ level i := by
  induction path with
  | refl => exact Nat.le_refl _
  | next made selected hit _ ih =>
      exact Nat.le_trans ih (grade.output made selected hit)

theorem gradingLinkDecreases (grade : Grading edge prod use level)
    (link : Link edge prod (Need edge prod use) i j) :
    level j < level i := by
  obtain ⟨a,b,c,d,first,last,path⟩ := link
  exact Nat.lt_of_le_of_lt (throughRank grade path)
    (grade.input first)

private theorem noReachSelf {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {i a b : V}
    (conflict : ConflictAt edge prod (Need edge prod use) i a b)
    (noSelf : ∀ {j}, ¬Link edge prod (Need edge prod use) j j)
    (path : Through edge prod (Need edge prod use) a i) : False := by
  apply noSelf
  exact ⟨a,b,a,b,conflict,conflict,path⟩

private theorem noReachLink {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {i j a b c d : V}
    (first : ConflictAt edge prod (Need edge prod use) i a b)
    (last : ConflictAt edge prod (Need edge prod use) j c d)
    (noLink : ¬Link edge prod (Need edge prod use) i j)
    (path : Through edge prod (Need edge prod use) a j) : False := by
  apply noLink
  exact ⟨a,b,c,d,first,last,path⟩

private theorem forwardNoQToP {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {p q : V}
    (heads : TwoHeads edge prod use p q) :
    ¬Through edge prod (Need edge prod use) q p := by
  intro path
  obtain ⟨x,y,c,k,first,last,forwardPath⟩ := heads.forward
  have combined := Through.trans forwardPath path
  exact heads.noSelf (⟨x,y,x,y,first,first,combined⟩)

private theorem rankP {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {p q : V} :
    rank edge prod use p q p = 2 := by
  have self : Through edge prod (Need edge prod use) p p := .refl
  simp [rank, self]

private theorem rankQ {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {p q : V} (heads : TwoHeads edge prod use p q) :
    rank edge prod use p q q = 1 := by
  have noP := forwardNoQToP heads
  have self : Through edge prod (Need edge prod use) q q := .refl
  simp [rank, noP, self]

private theorem rankOutput {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {p q v a b : V}
    (made : prod v) (selected : Need edge prod use v) (hit : edge v a b) :
    rank edge prod use p q b ≤ rank edge prod use p q v := by
  classical
  by_cases bp : Through edge prod (Need edge prod use) b p
  · have vp : Through edge prod (Need edge prod use) v p :=
      .next made selected hit bp
    simp [rank, bp, vp]
  · by_cases bq : Through edge prod (Need edge prod use) b q
    · have vq : Through edge prod (Need edge prod use) v q :=
        .next made selected hit bq
      by_cases vp : Through edge prod (Need edge prod use) v p
      · simp [rank, bp, bq, vp]
      · simp [rank, bp, bq, vp, vq]
    · simp [rank, bp, bq]

private theorem rankInputP {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {p q a b : V}
    (heads : TwoHeads edge prod use p q)
    (conflict : ConflictAt edge prod (Need edge prod use) p a b) :
    rank edge prod use p q a < rank edge prod use p q p := by
  rw [rankP]
  by_cases path : Through edge prod (Need edge prod use) a p
  · exact False.elim (noReachSelf conflict heads.noSelf path)
  · by_cases other : Through edge prod (Need edge prod use) a q <;>
      simp [rank, path, other]

private theorem rankInputQ {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {p q a b : V}
    (heads : TwoHeads edge prod use p q)
    (conflict : ConflictAt edge prod (Need edge prod use) q a b) :
    rank edge prod use p q a < rank edge prod use p q q := by
  rw [rankQ heads]
  by_cases pathP : Through edge prod (Need edge prod use) a p
  · obtain ⟨c,d,last⟩ := heads.qConflict
    obtain ⟨x,y,lastP⟩ := heads.pConflict
    exact False.elim (noReachLink conflict lastP heads.noReverse pathP)
  · by_cases pathQ : Through edge prod (Need edge prod use) a q
    · exact False.elim (noReachSelf conflict heads.noSelf pathQ)
    · simp [rank, pathP, pathQ]

/-- A one-way pair of heads has a three-level grading.  Outputs of selected
    producers cost zero, while the selected input of each conflict is strictly
    lower than its head.  The theorem is graph-only.  It does not claim that
    these three levels alone provide the existing two-level `Split` typing
    construction. -/
theorem threeLevelGrading {V : Type} {edge : V → V → V → Prop}
    {prod use : V → Prop} {p q : V} (heads : TwoHeads edge prod use p q) :
    Grading edge prod use (rank edge prod use p q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases hp : Through edge prod (Need edge prod use) v p
    · simp [rank, hp]
    · by_cases hq : Through edge prod (Need edge prod use) v q <;>
        simp [rank, hp, hq]
  · intro v a b made selected hit
    exact rankOutput made selected hit
  · intro v a b conflict
    rcases heads.covers conflict with rfl | rfl
    · exact rankInputP heads conflict
    · exact rankInputQ heads conflict

/-- A grading makes every link strictly descend. Therefore no graded graph can
    contain links in both directions. This is the exact reciprocal obstruction
    supplied by the proposed three-level interface. -/
theorem noReciprocalFromGrading (grade : Grading edge prod use level)
    (forward : Link edge prod (Need edge prod use) p q)
    (backward : Link edge prod (Need edge prod use) q p) : False := by
  have down := gradingLinkDecreases grade forward
  have up := gradingLinkDecreases grade backward
  omega

end
end Problem5.Work.Q068Height
