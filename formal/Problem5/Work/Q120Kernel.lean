import Problem5.Work.Q120Check
import Problem5.Work.Q120Arity
import Problem5.Work.Q120Flexible
import Problem5.Work.Q115BucketProof

namespace Problem5.Work.Q120Kernel
open Q115ShapeTyping (Shape shape)
open Q120Pair (IsAnswer second)
open Q120Coverage (Minimum bodies candidates)
open Q001Basis (closeTerm)
open Q115BucketProof (AllFrom entry)

local macro "old%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev inside := old% Q120Coverage inside
private abbrev surface := old% Q120Coverage surface
private abbrev closeShape := old% Q115ShapeCover closeShape
private abbrev infer := old% Q110FiniteTyping infer

private theorem innerShape (mem : m ∈ inside k l n s) : shape m = s := by
  induction s generalizing m l n with
  | var =>
    change m ∈ (if n == 0 then (List.range (l+k)).map Term.var
      else if n == 1 then [.var (l-1)] else []) at mem
    split at mem
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
    · split at mem
      · rw [List.mem_singleton] at mem
        subst m
        rfl
      · contradiction
  | lam b ih =>
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp mem
    exact congrArg Shape.lam (ih hm)
  | app f u hf hu =>
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,h⟩ := List.mem_filterMap.mp rest
    split at h
    · cases h
      exact congr (congrArg Shape.app (hf ha)) (hu hb)
    · contradiction

private theorem outerShape (mem : m ∈ surface k o s) : shape m = s := by
  induction s generalizing m o with
  | var =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  | lam b =>
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp mem
    exact congrArg Shape.lam (innerShape hm)
  | app f u hf hu =>
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,h⟩ := List.mem_filterMap.mp rest
    split at h
    · cases h
      exact congr (congrArg Shape.app (hf ha)) (hu hb)
    · contradiction

def uniform (s : Shape) : Bool :=
  (Q118CoverageDepth.depth 0 s).isSome || (Q120Flexible.rank s).isSome ||
    (Q120Arity.rank 18 s).isSome

private theorem hard (h : IsAnswer m) : uniform (shape m) = false := by
  suffices uniform (shape m) ≠ true from Bool.eq_false_iff.mpr this
  intro yes
  apply h.2.2.2
  rcases Bool.or_eq_true_iff.mp yes with first | last
  · apply Q110FiniteTyping.coveredSound _ h.2.2.1
    exact (Bool.or_eq_true_iff.mp first).elim (Q118CoverageDepth.depthSound h.1)
      (Q120Flexible.covered h.1)
  · exact Q120Arity.typable h.1 last

/-- Avoid running the unifier in the kernel. Supply explicit typings
also for the simply typable part of the list. -/
def remaining (k : Nat) (s : Shape) : List Term :=
  if uniform (closeShape k s) then []
  else (surface k false s).filterMap fun m =>
    let t := closeTerm k m
    if (infer 18 [] t).isSome then none else some t

private theorem included (h : IsAnswer m) (hm : m ∈ candidates k s) : m ∈ remaining k s := by
  rw [candidates] at hm
  split at hm
  · contradiction
  · obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp hm
    dsimp only at eq
    split at eq
    · contradiction
    · cases eq
      have same : closeShape k s = shape (closeTerm k b) := by
        rw [← outerShape hb]
        exact (old% Q110CoverageSeventeen close) k b
      have bad : (infer 18 [] (closeTerm k b)).isSome = false := by
        rw [← h.2.1]
        apply Bool.eq_false_iff.mpr
        intro hit
        exact h.2.2.2 (Q110FiniteTyping.coveredSound (Bool.or_eq_true_iff.mpr (.inr hit)) h.2.2.1)
      rw [remaining, same, hard h, if_neg (by decide)]
      exact List.mem_filterMap.mpr ⟨b,hb,by simp [bad]⟩

def Resolved (ms : List Term) :=
  ∀ m ∈ ms, IsAnswer m → m = Q110Minimum.witness ∨ m = second

def Done (k : Nat) (ss : List Shape) := Resolved (ss.flatMap (remaining k))

theorem appendResolved (left : Resolved a) (right : Resolved b) : Resolved (a ++ b) :=
  fun m mem => (List.mem_append.mp mem).elim (left m) (right m)

theorem appendDone (left : Done k a) (right : Done k b) : Done k (a ++ b) := by
  rw [Done,List.flatMap_append]
  exact appendResolved left right

theorem ofList (h : Resolved ms) (eq : ss.flatMap (remaining k) = ms) : Done k ss :=
  by rw [Done,eq]; exact h

theorem ofShape (h : Done k ss) (eq : xs = ss) : Done k xs := eq ▸ h

theorem nil : Resolved [] := by intro m mem; contradiction

def Row (k : Nat) := AllFrom (fun i => Done k (bodies k i)) 0 16

theorem classification (min : Minimum) (rows : AllFrom Row 0 11) :
    ∀ m, IsAnswer m ↔ m = Q110Minimum.witness ∨ m = second := by
  intro m
  constructor
  · intro h
    obtain ⟨k,i,hk,hi,mem⟩ := Q120Coverage.reduction min h
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp mem
    have row := entry rows (i := k) (Nat.zero_le _) (by omega)
    have group : Done k (bodies k i) := entry row (Nat.zero_le _) (by omega)
    exact group m (List.mem_flatMap.mpr ⟨s,hs,included h hm⟩) h
  · rintro (rfl | rfl)
    · exact Q120Pair.pair.1
    · exact Q120Pair.pair.2.1

end Problem5.Work.Q120Kernel
