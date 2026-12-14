import Problem5.Work.Q120Kernel

namespace Problem5.Work.Q120Padding
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (nodes Separates)
open Q110Local (Site)
open Q110Head (Least)
open Q115ShapeTyping (shape)
open Q115ShapeCover (sizeShape)
open Q115BucketProof (AllFrom entry)
open Q120Coverage (Minimum bodies candidates bucket)
open Q120Kernel (Row Done Resolved)
open Q120Pair (IsAnswer second)

local macro "old%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev Eligible := old% Q120Coverage Eligible

private theorem enlarge (sc : InScope i m) (le : i ≤ j) : InScope j m := by
  induction m generalizing i j with
  | var => exact Nat.lt_of_lt_of_le sc le
  | lam b ih => exact ih sc (Nat.succ_le_succ le)
  | app f u left right => exact ⟨left sc.1 le,right sc.2 le⟩

/-- No occurrence starts referring to an added outer binder. -/
private theorem narrow (s : Site n j m l u) (sc : InScope (j+k) m) : Site k j m l u := by
  induction s with
  | here lo _ => exact .here lo sc.1
  | lam _ ih => exact .lam (ih (by simpa only [InScope,Nat.add_right_comm] using sc))
  | left _ ih => exact .left (ih sc.1)
  | right _ ih => exact .right (ih sc.2)

private theorem widen (e : Eligible k 0 m) (le : k ≤ n) : Eligible n 0 m := by
  obtain ⟨⟨sc,clear,cuts,calls⟩,extra⟩ := e
  apply (old% Q120Coverage Eligible.mk) _ extra
  apply (old% Q110CoverageSeventeen Good.mk) _ clear cuts
  · exact fun s => calls (narrow s sc)
  · exact enlarge sc (by omega)

private theorem live (h : Least (closeTerm k m)) (lt : k < n) (a : IsAnswer (closeTerm n m)) :
    closeTerm n m ∈ candidates n (shape m) := by
  have miss : Q110FiniteTyping.covered (closeTerm n m) = false :=
    Bool.eq_false_iff.mpr fun hit => a.2.2.2 (Q110FiniteTyping.coveredSound hit a.2.2.1)
  have basic : Q110OrdinaryEleven.ordinary (closeTerm n m) = false :=
    Bool.eq_false_iff.mpr fun hit => a.2.2.2 (Q110OrdinaryEleven.ordinarySound hit)
  have e := widen ((old% Q120Coverage initial) h) (Nat.le_of_lt lt)
  have surf := (old% Q120Coverage surfaceMem) e (Q110Head.required h) false (by simp)
  rw [candidates]
  split
  · rename_i hit
    have eq : (old% Q120Coverage closeShape) n (shape m) = shape (closeTerm n m) :=
      (old% Q110CoverageSeventeen close) n m
    rw [eq] at hit
    exact Bool.noConfusion (miss.symm.trans (Q118CoverageDepth.depthSound a.1 hit))
  · exact List.mem_filterMap.mpr ⟨m,surf,by simp [miss,basic]⟩

/-- The original term is least. Its padded version need only separate.
The same first operator is used in the traversal of the larger prefix. -/
private theorem padded (h : Least (closeTerm k m)) (lt : k < n) (a : IsAnswer (closeTerm n m)) :
    ∃ l i, l ≤ 10 ∧ i ≤ 15 ∧ closeTerm n m ∈ bucket l i := by
  induction m generalizing n k with
  | var => exact (Q110Head.notProjection h).elim
  | lam b ih => exact ih (k := k+1) (n := n+1) h (by omega) a
  | app f u _ _ =>
    have e := (old% Q110CoverageSeventeen initial) h
    have pf := Q110CoverageSeventeen.firstOperator h
    have pu : 0 < nodes u := by cases u <;> simp [nodes]
    have sz := a.2.1
    rw [Q110OuterCall.closeSize,nodes] at sz
    have pass := Q110Head.required h
    rw [Q110Head.passes.eq_def,Bool.and_eq_true,Bool.and_eq_true] at pass
    refine ⟨n,nodes f,by omega,by omega,List.mem_flatMap.mpr ⟨_,?_,live h lt a⟩⟩
    have cond : 6 ≤ nodes f ∧ n+nodes f < 17 ∧ (0 < n ∨ n+nodes f+1 < 17) := by omega
    have eq : 17-n-nodes f = nodes u := by omega
    simp only [shape,bodies,if_pos cond,eq,List.mem_flatMap,List.mem_map,List.mem_filter]
    have left := (old% Q110CoverageSeventeen Good.left) e
    have right := (old% Q110CoverageSeventeen Good.right) e
    refine ⟨shape f, ⟨?_, Bool.and_eq_true_iff.mpr
      ⟨(old% Q110CoverageSeventeen viableOf) left (fun _ => ⟨rfl,pass.1.2⟩),?_⟩⟩,
      shape u,⟨?_,(old% Q110CoverageSeventeen viableOf) right (fun _ => ⟨rfl,pass.2⟩)⟩,rfl⟩
    · rw [← sizeShape]; exact (old% Q115ShapeCover inShapes) _ (Nat.le_refl _)
    · cases f with
      | var => exact pass.1.1
      | app => rfl
      | lam =>
        change decide (1 < nodes u) = true
        apply decide_eq_true
        cases u with
        | var => exact Bool.noConfusion (Bool.and_eq_true_iff.mp pass.1.1).2
        | lam b =>
          have : 0 < nodes b := by cases b <;> simp [nodes]
          rw [nodes]; omega
        | app b c =>
          have : 0 < nodes b := by cases b <;> simp [nodes]
          rw [nodes]; omega
    · rw [← sizeShape]; exact (old% Q115ShapeCover inShapes) _ (Nat.le_refl _)

private theorem lift (sc : InScope 0 m) (sep : Separates m) :
    InScope 0 (.lam m) ∧ Separates (.lam m) := by
  obtain ⟨g,t,_,hp⟩ := sep.1
  have weak : Positive.HasType [.var 0] m t :=
    (old% Q110OuterCall restrictSource) hp sc (by omega)
  exact ⟨enlarge (j := 1) sc (by decide),⟨[],_,by simp,.lam rfl weak⟩,
    fun ht => sep.2 (Q001Basis.openOfClosed (n := 1) ht)⟩

private theorem add (r : Nat) (sc : InScope 0 m) (sep : Separates m) :
    InScope 0 (closeTerm r m) ∧ Separates (closeTerm r m) := by
  induction r generalizing m with
  | zero => exact ⟨sc,sep⟩
  | succ r ih => exact ih (lift sc sep).1 (lift sc sep).2

private theorem outer (r : Nat) (m : Term) : closeTerm (r+1) m = .lam (closeTerm r m) := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih => exact ih (.lam m)

def Complete := ∀ k i, k ≤ 10 → i ≤ 15 → Resolved (bucket k i)

/-- W uses the binder before its application, and V starts with an
application. Hence neither can arise by adding an unused outer binder. -/
private theorem bound (checked : Complete) (h : Least m) : 18 ≤ nodes m := by
  by_cases enough : 18 ≤ nodes m
  · exact enough
  obtain ⟨r,eq⟩ : ∃ r, nodes m + (r+1) = 18 := ⟨17-nodes m,by omega⟩
  obtain ⟨sc,sep⟩ := add (r+1) h.closed h.sep
  have a : IsAnswer (closeTerm (r+1) m) := ⟨sc,(Q110OuterCall.closeSize _ _).trans eq,sep⟩
  obtain ⟨l,i,hl,hi,mem⟩ := padded (k := 0) (m := m) h (Nat.succ_pos r) a
  have pair := checked l i hl hi _ mem a
  rw [outer] at pair
  rcases pair with same | same
  · have body : closeTerm r m = Q110Minimum.core := Term.lam.inj same
    have closed := (add r h.closed h.sep).1
    rw [body] at closed
    exact (Nat.lt_irrefl 1 closed.1.2.2).elim
  · contradiction

theorem minimum (checked : Complete) : Minimum := by
  intro m sc pos neg
  suffices all : ∀ n u, nodes u = n → InScope 0 u → Separates u → 18 ≤ n from
    all _ m rfl sc ⟨pos,neg⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u eq closed sep
    by_cases enough : 18 ≤ n
    · exact enough
    rw [← eq]
    apply bound checked
    refine ⟨closed,sep,?_⟩
    intro w cl sw
    by_cases less : nodes w < n
    · have := ih _ less w rfl cl sw
      omega
    · omega

theorem byRows (rows : AllFrom Row 0 11) : Complete := by
  intro k i hk hi m mem h
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp mem
  have row := entry rows (i := k) (Nat.zero_le _) (by omega)
  have group : Done k (bodies k i) := entry row (Nat.zero_le _) (by omega)
  exact group m (List.mem_flatMap.mpr ⟨s,hs,(old% Q120Kernel included) h hm⟩) h

theorem bySweep (ok : Q120Check.sweep e = true) : Complete := by
  intro k i hk hi m mem h
  have row := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
  exact Q120Check.checkedSound (List.all_eq_true.mp row i (List.mem_range.mpr (by omega))) mem h

theorem classification (checked : Complete) :
    ∀ m, IsAnswer m ↔ m = Q110Minimum.witness ∨ m = second := by
  intro m
  constructor
  · intro h
    obtain ⟨k,i,hk,hi,mem⟩ := Q120Coverage.reduction (minimum checked) h
    exact checked k i hk hi _ mem h
  · rintro (rfl | rfl)
    · exact Q120Pair.pair.1
    · exact Q120Pair.pair.2.1

end Problem5.Work.Q120Padding
