import Problem5.Work.Q110Erased
import Problem5.Work.Q110OrdinaryEleven
import Problem5.Work.Q120Pair

namespace Problem5.Work.Q120Coverage
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (Context nodes redex)
open Q031FixedObserver (occurrences)
open Q110Head (Least passes)
open Q110Local (uses demand)
open Q110Saturated (bare bareRequired)
open Q115ShapeTyping (Shape shape)
open Q115ShapeCover (size sizeShape)

local macro "old%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private abbrev Good := old% Q110CoverageSeventeen Good
private abbrev skip := old% Q110CoverageSeventeen skip
private abbrev viable := old% Q110CoverageSeventeen viable
private abbrev leaves := old% Q110CoverageSeventeen leaves
private abbrev shapes := old% Q115ShapeCover shapes
private abbrev closeShape := old% Q115ShapeCover closeShape

/-- The two additional redex tests used by the size-18 search. -/
private def extra (l : Nat) (b u : Term) :=
  (occurrences 0 b != 0 || (uses l 0 u && demand l 0 false u)) &&
  (!(u == Term.identity || u == Term.kestrel) || bare 0 b)

private def keep (l : Nat) (f u : Term) :=
  !(skip l f u) && match f with
  | .lam b => extra l b u
  | _ => true

private structure Eligible (k l : Nat) (m : Term) : Prop where
  good : Good k l m
  more : ∀ c : Context, ∀ b u, m = c.fill (redex b u) →
    extra (l + Q110Erased.depth c) b u = true

private theorem initial (h : Least (closeTerm k m)) : Eligible k 0 m := by
  refine ⟨(old% Q110CoverageSeventeen initial) h,?_⟩
  intro c b u eq
  subst m
  rw [Nat.zero_add,extra,Bool.and_eq_true]
  constructor
  · by_cases erased : occurrences 0 b = 0
    · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        (Q110Erased.necessary c h erased)))
    · simp [erased]
  · have projection (p : Q110Saturated.Projection) (same : u = p.term) : bare 0 b = true := by
      subst u
      apply bareRequired ((old% Q110Erased prefixCtx) k c) p
      rw [(old% Q110Erased fill)]
      exact h
    by_cases p : u = Term.identity ∨ u = Term.kestrel
    · exact Bool.or_eq_true_iff.mpr (.inr (p.elim (projection .I) (projection .K)))
    · simp only [not_or] at p
      simp [p.1,p.2]

private theorem Eligible.body (e : Eligible k l (.lam b)) : Eligible k (l+1) b := by
  refine ⟨(old% Q110CoverageSeventeen Good.body) e.good,?_⟩
  intro c a u eq
  simpa [Q110Erased.depth,Nat.add_assoc,Nat.add_comm 1] using
    e.more (.lam c) a u (congrArg Term.lam eq)

private theorem Eligible.left (e : Eligible k l (.app f u)) : Eligible k l f :=
  ⟨(old% Q110CoverageSeventeen Good.left) e.good,
    fun c a b eq => e.more (.left c u) a b (congrArg (Term.app · u) eq)⟩

private theorem Eligible.right (e : Eligible k l (.app f u)) : Eligible k l u :=
  ⟨(old% Q110CoverageSeventeen Good.right) e.good,
    fun c a b eq => e.more (.right f c) a b (congrArg (Term.app f) eq)⟩

private theorem Eligible.kept (e : Eligible k l (.app f u)) : keep l f u = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by rw [Bool.not_eq_true']; exact (old% Q110CoverageSeventeen Good.keep) e.good,?_⟩
  cases f with
  | lam b => exact e.more .hole b u rfl
  | var | app => rfl

/-- Within a surface lambda, require n further uses of its binder. -/
private def inside (k l n : Nat) : Shape → List Term
  | .var => if n == 0 then (List.range (l+k)).map Term.var
            else if n == 1 then [.var (l-1)] else []
  | .lam b => (inside k (l+1) n b).map Term.lam
  | .app f u =>
      (inside k l (n - leaves u) f).flatMap fun a =>
        (inside k l (n - occurrences (l-1) a) u).filterMap fun b =>
          if keep l a b then some (.app a b) else none

private theorem insideMem (e : Eligible k l m) (pos : 0 < l)
    (need : n ≤ occurrences (l-1) m) : m ∈ inside k l n (shape m) := by
  induction m generalizing l n with
  | var i =>
    rw [shape,inside]
    by_cases z : n = 0
    · subst n
      simp only [beq_self_eq_true,if_true]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr ((old% Q110CoverageSeventeen Good.sc) e.good),rfl⟩
    · simp only [occurrences] at need
      split at need
      · rename_i eq
        simp [show n = 1 by omega,eq]
      · omega
  | lam b ih =>
    rw [shape,inside]
    rw [occurrences, show l-1+1=l by omega] at need
    exact List.mem_map.mpr ⟨_,ih e.body (by omega) (by simpa using need), rfl⟩
  | app f u left right =>
    rw [shape,inside]
    rw [occurrences] at need
    have bound : occurrences (l-1) u ≤ leaves (shape u) :=
      (old% Q110CoverageSeventeen count) u (l-1)
    exact List.mem_flatMap.mpr ⟨f,left e.left pos (by omega),
      List.mem_filterMap.mpr ⟨u,right e.right pos (by omega),by simp [e.kept]⟩⟩

private def surface (k : Nat) (op : Bool) : Shape → List Term
  | .var => (List.range k).map Term.var
  | .lam b => (inside k 1 (if op then 2 else 0) b).map Term.lam
  | .app f u =>
      let args := surface k false u
      (surface k true f).flatMap fun a =>
        args.filterMap fun b => if keep 0 a b then some (.app a b) else none

private theorem surfaceMem (e : Eligible k 0 m) (pass : passes m = true)
    (op : Bool) (dup : op = true → Q110Sixteen.operator m = true) :
    m ∈ surface k op (shape m) := by
  induction m generalizing op with
  | var i =>
    have sc : i < 0+k := (old% Q110CoverageSeventeen Good.sc) e.good
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  | lam b =>
    rw [shape,surface]
    refine List.mem_map.mpr ⟨_,insideMem e.body (by decide) ?_,rfl⟩
    cases op
    · exact Nat.zero_le _
    · exact of_decide_eq_true (dup rfl)
  | app f u left right =>
    rw [passes.eq_def,Bool.and_eq_true,Bool.and_eq_true] at pass
    have hf : Q110Sixteen.operator f = true := by
      cases f <;> first | exact pass.1.1 | exact (Bool.and_eq_true_iff.mp pass.1.1).1
    rw [shape,surface]
    exact List.mem_flatMap.mpr ⟨f,left e.left pass.1.2 true (fun _ => hf),
      List.mem_filterMap.mpr ⟨u,right e.right pass.2 false (by simp),by simp [e.kept]⟩⟩

/-- k initial lambdas, i nodes to the left of the first application,
17-k-i to its right. Only generate viable children. -/
def bodies (k i : Nat) : List Shape :=
  if 6 ≤ i ∧ k+i < 17 ∧ (0 < k ∨ k+i+1 < 17) then
    let j := 17-k-i
    let fs := (shapes i i).filter fun f => viable true f &&
      match f with
      | .var => false
      | .lam _ => decide (1 < j)
      | .app _ _ => true
    let us := (shapes j j).filter (viable true)
    fs.flatMap fun f => us.map (.app f)
  else []

def candidates (k : Nat) (s : Shape) : List Term :=
  if (Q118CoverageDepth.depth 0 (closeShape k s)).isSome then []
  else (surface k false s).filterMap fun m =>
    let t := closeTerm k m
    if Q110FiniteTyping.covered t || Q110OrdinaryEleven.ordinary t then none else some t

def bucket (k i : Nat) := (bodies k i).flatMap (candidates k)

private theorem live (h : Least (closeTerm k m)) :
    closeTerm k m ∈ candidates k (shape m) := by
  have miss : Q110FiniteTyping.covered (closeTerm k m) = false := by
    cases c : Q110FiniteTyping.covered (closeTerm k m) with
    | false => rfl
    | true => exact (h.sep.2 (Q110FiniteTyping.coveredSound c h.sep.1)).elim
  have hard : Q110OrdinaryEleven.ordinary (closeTerm k m) = false := by
    cases c : Q110OrdinaryEleven.ordinary (closeTerm k m) with
    | false => rfl
    | true => exact (h.sep.2 (Q110OrdinaryEleven.ordinarySound c)).elim
  rw [candidates]
  split
  · rename_i hit
    have same : closeShape k (shape m) = shape (closeTerm k m) :=
      (old% Q110CoverageSeventeen close) k m
    rw [same] at hit
    have yes := Q118CoverageDepth.depthSound h.closed hit
    exact Bool.noConfusion (miss.symm.trans yes)
  · exact List.mem_filterMap.mpr ⟨m,surfaceMem (initial h) (Q110Head.required h) false (by simp),
      by simp [miss,hard]⟩

private theorem pos (m : Term) : 0 < nodes m := by cases m <;> simp [nodes]

private theorem coveredCore (h : Least (closeTerm k m)) (sz : nodes (closeTerm k m) = 18) :
    ∃ l i, l ≤ 10 ∧ i ≤ 15 ∧ closeTerm k m ∈ bucket l i := by
  induction m generalizing k with
  | var i => exact (Q110Head.notProjection h).elim
  | lam b ih => exact ih (k := k+1) h sz
  | app f u _ _ =>
    have e := initial h
    have pf := Q110CoverageSeventeen.firstOperator h
    have pu := pos u
    rw [Q110OuterCall.closeSize,nodes] at sz
    have arg : 0 < k ∨ k+nodes f+1 < 17 := by
      cases u with
      | var i =>
        have sc : i < 0+k := (old% Q110CoverageSeventeen Good.sc) e.right.good
        omega
      | lam b => rw [nodes] at sz; have := pos b; omega
      | app a b => rw [nodes] at sz; have := pos a; omega
    have p := Q110Head.required h
    rw [passes.eq_def,Bool.and_eq_true,Bool.and_eq_true] at p
    refine ⟨k,nodes f,by omega,by omega,List.mem_flatMap.mpr ⟨_,?_,live h⟩⟩
    have cond : 6 ≤ nodes f ∧ k+nodes f < 17 ∧ (0 < k ∨ k+nodes f+1 < 17) := by omega
    have eq : 17-k-nodes f = nodes u := by omega
    simp only [shape,bodies,if_pos cond,eq,List.mem_flatMap,List.mem_map,List.mem_filter]
    refine ⟨shape f, ⟨?_, Bool.and_eq_true_iff.mpr
      ⟨(old% Q110CoverageSeventeen viableOf) e.left.good (fun _ => ⟨rfl,p.1.2⟩),?_⟩⟩,
      shape u,⟨?_,(old% Q110CoverageSeventeen viableOf) e.right.good (fun _ => ⟨rfl,p.2⟩)⟩,rfl⟩
    · rw [← sizeShape]; exact (old% Q115ShapeCover inShapes) _ (Nat.le_refl _)
    · cases f with
      | var => exact p.1.1
      | app => rfl
      | lam =>
        change decide (1 < nodes u) = true
        apply decide_eq_true
        cases u with
        | var => exact Bool.noConfusion (Bool.and_eq_true_iff.mp p.1.1).2
        | lam b => rw [nodes]; have := pos b; omega
        | app a b => rw [nodes]; have := pos a; omega
    · rw [← sizeShape]; exact (old% Q115ShapeCover inShapes) _ (Nat.le_refl _)

theorem covered (h : Least m) (sz : nodes m = 18) :
    ∃ k i, k ≤ 10 ∧ i ≤ 15 ∧ m ∈ bucket k i := coveredCore (k := 0) h sz

/-- The already established lower bound is the only mathematical input
needed to pass from an arbitrary size-18 separator to a least one. -/
def Minimum := ∀ {m}, InScope 0 m → Positive.Typable m → ¬ Omega.Typable m → 18 ≤ nodes m

theorem reduction (small : Minimum) (h : Q120Pair.IsAnswer m) :
    ∃ k i, k ≤ 10 ∧ i ≤ 15 ∧ m ∈ bucket k i :=
  covered ⟨h.1,⟨h.2.2.1,h.2.2.2⟩,fun _ sc sep => h.2.1 ▸ small sc sep.1 sep.2⟩ h.2.1

end Problem5.Work.Q120Coverage
