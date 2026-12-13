import Problem5.Work.Q110SixteenCuts
import Problem5.Work.Q118CoverageLookup

namespace Problem5.Work.Q110CoverageSixteen
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (nodes)
open Q031FixedObserver (occurrences)
open Q110OuterCall (projection prune)
open Q110Head (Least passes nonvariable)
open Q115ShapeTyping (Shape shape)
open Q118CoverageDepth (depth depthSound)

private def proj : Shape → Bool
  | .var => true
  | .lam b => proj b
  | .app _ _ => false

private theorem projExact (scope : InScope d m) : proj (shape m) = projection d m := by
  induction m generalizing d with
  | var i => simp [shape, proj, projection, show i < d from scope]
  | lam b ih => exact ih scope
  | app => rfl

open Lean (mkIdent mkPrivateNameCore)
local macro "outerSite%" : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q110OuterCall
    `Problem5.Work.Q110OuterCall.atRoot)

/-- Under a local lambda, a variable applied to a projection must be local. -/
private def inner (k l : Nat) (restricted : Bool) : Shape → (Term → Bool) → Bool
  | .var, test => (List.range (if restricted then l else l+k)).all fun i => test (.var i)
  | .lam b, test => inner k (l+1) false b (fun t => test (.lam t))
  | .app f u, test => inner k l (proj u) f fun a =>
      inner k l false u fun b => test (.app a b)

private theorem innerAll (sc : InScope (l+k) m) (ok : prune k l m = false)
    (limit : ∀ i, m = .var i → r = true → i < l)
    (checked : inner k l r (shape m) test = true) : test m = true := by
  induction m generalizing l r test with
  | var i =>
    apply List.all_eq_true.mp checked i
    apply List.mem_range.mpr
    split
    · exact limit i rfl ‹_›
    · exact sc
  | lam b ih =>
    exact ih (l := l+1) (r := false) (by simpa [Nat.add_right_comm, Nat.add_assoc,
      Nat.add_comm, InScope] using sc) ok (by simp) checked
  | app f u left right =>
    simp only [prune, Bool.or_eq_false_iff] at ok
    have loc : ∀ i, f = .var i → proj (shape u) = true → i < l := by
      intro i eq arg
      subst f
      rw [projExact sc.2] at arg
      have hi : i < l+k := sc.1
      by_cases lo : l ≤ i
      case neg => omega
      exfalso
      have hit : outerSite% k l u (.var i) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨lo,hi⟩,arg⟩
      exact Bool.noConfusion (hit.symm.trans ok.1.1)
    exact right sc.2 ok.2 (r := false) (by simp) (test := fun b => test (.app f b))
      (left sc.1 ok.1.2 loc (test := fun a => inner k l false (shape u)
        fun b => test (.app a b)) checked)

private def eligible (u : Shape) : Term → Bool
  | .var _ => false
  | .lam b => decide (2 ≤ occurrences 0 b) && (match u with | .var => false | _ => true)
  | .app _ _ => true

private def surface (k : Nat) : Shape → (Term → Bool) → Bool
  | .var, test => (List.range k).all fun i => test (.var i)
  | .lam b, test => inner k 1 false b fun a => test (.lam a)
  | .app f u, test => surface k f fun a =>
      !eligible u a || surface k u fun b => test (.app a b)

private theorem surfaceAll (sc : InScope k m) (ok : prune k 0 m = false)
    (head : passes m = true) (checked : surface k (shape m) test = true) : test m = true := by
  induction m generalizing test with
  | var i => exact List.all_eq_true.mp checked i (List.mem_range.mpr sc)
  | lam b =>
    exact innerAll (m := b) (l := 1) (k := k) (r := false)
      (by rw [Nat.add_comm]; exact sc) ok (by simp) (test := fun t => test (.lam t)) checked
  | app f u left right =>
    simp only [prune, Bool.or_eq_false_iff] at ok
    rw [passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at head
    have allow : eligible (shape u) f = true := by
      cases f <;> cases u <;> exact head.1.1
    have h := left sc.1 ok.1.2 head.1.2 (test := fun a =>
      !eligible (shape u) a || surface k (shape u) fun b => test (.app a b)) checked
    simp only [allow, Bool.not_true, Bool.false_or] at h
    exact right sc.2 ok.2 head.2 (test := fun b => test (.app f b)) h


/-- Reject impossible heads before generating any indices. -/
private def potential : Shape → Bool
  | .app f u =>
      (match f with
       | .var => false
       | .lam _ => match u with | .var => false | _ => true
       | .app _ _ => true) && potential f && potential u
  | .var | .lam _ => true

private theorem possible (h : passes m = true) : potential (shape m) = true := by
  induction m with
  | var | lam => rfl
  | app f u left right =>
    rw [passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [shape, potential.eq_def, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, left h.1.2⟩,right h.2⟩
    cases f <;> cases u <;> first | rfl | exact h.1.1 | exact (Bool.and_eq_true_iff.mp h.1.1).2

local macro "cover%" id:ident : term => do
  return mkIdent (mkPrivateNameCore `Problem5.Work.Q115ShapeCover
    (`Problem5.Work.Q115ShapeCover ++ id.getId))

private abbrev shapes := cover% shapes
private abbrev closeShape := cover% closeShape
private abbrev inhab := cover% inhab

/-- Each shape is the body after the leading k lambdas. -/
def bodies (k i : Nat) : List Shape :=
  if k+i < 15 then
    let j := 15-k-i
    let fs := (shapes i i).filter fun f => potential f && match f with
      | .var => false
      | .lam _ => decide (1 < j)
      | .app _ _ => true
    fs.flatMap fun f => ((shapes j j).filter potential).map (.app f)
  else []

def check (test : Term → Bool) (k : Nat) (s : Shape) : Bool :=
  !inhab k s || (depth 0 (closeShape k s)).isSome ||
    surface k s (fun m => test (closeTerm k m))

private theorem scope (h : InScope 0 (closeTerm k m)) : InScope k m := by
  induction k generalizing m with
  | zero => exact h
  | succ _ ih => exact ih (m := .lam m) h

private theorem close (k : Nat) (m : Term) : closeShape k (shape m) = shape (closeTerm k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ _ ih => exact ih (.lam m)

private theorem sound (h : Least (closeTerm k m)) (hit : check test k (shape m) = true) :
    Q110FiniteTyping.covered (closeTerm k m) = true ∨ test (closeTerm k m) = true := by
  have sc := scope h.closed
  rcases Bool.or_eq_true_iff.mp hit with left | right
  · rcases Bool.or_eq_true_iff.mp left with impossible | easy
    · have yes : inhab k (shape m) = true := (cover% inhabitedOf) m sc
      simp [yes] at impossible
    · rw [close] at easy
      exact .inl (depthSound h.closed easy)
  · exact .inr (surfaceAll sc (Q110OuterCall.least h.closed h.sep h.least)
      (Q110Head.required h) (test := fun t => test (closeTerm k t)) right)

open Q115ShapeCover (size sizeShape)

def bucket (test : Term → Bool) (k i : Nat) := (bodies k i).all (check test k)

theorem exhaust (rows : ∀ k i, k+1 < 15 → i < 15 → bucket test k i = true)
    (h : Least m) (sz : nodes m = 16) :
    Q110FiniteTyping.covered m = true ∨ test m = true := by
  suffices aux : ∀ v k, Least (closeTerm k v) → nodes (closeTerm k v) = 16 →
      Q110FiniteTyping.covered (closeTerm k v) = true ∨ test (closeTerm k v) = true from
    aux m 0 h sz
  intro v
  induction v with
  | var => intro _ least _; exact False.elim (Q110Head.notProjection least)
  | lam b ih => intro k least total; exact ih (k+1) least total
  | app f u _ _ =>
    intro k least total
    have pf : 0 < size (shape f) := (cover% sizePos) _
    have pu : 0 < size (shape u) := (cover% sizePos) _
    rw [Q110OuterCall.closeSize, nodes, ← sizeShape, ← sizeShape] at total
    have top := possible (Q110Head.required least)
    rw [shape, potential.eq_def, Bool.and_eq_true, Bool.and_eq_true] at top
    have row := rows k (size (shape f)) (by omega) (by omega)
    apply sound least
    apply List.all_eq_true.mp row
    have smaller : k + size (shape f) < 15 := by omega
    have eq : 15-k-size (shape f) = size (shape u) := by omega
    simp only [shape, bodies, if_pos smaller, eq, List.mem_flatMap, List.mem_map, List.mem_filter]
    refine ⟨shape f, ⟨(cover% inShapes) _ (Nat.le_refl _), Bool.and_eq_true_iff.mpr
      ⟨top.1.2,?_⟩⟩, shape u, ⟨(cover% inShapes) _ (Nat.le_refl _),top.2⟩,rfl⟩
    generalize shape f = a at *
    generalize shape u = b at *
    have site := top.1.1
    cases a <;> cases b <;> simp_all [size]
    · rename_i body
      have pos : 0 < size body := (cover% sizePos) _
      omega
    · rename_i fn arg
      have pos : 0 < size arg := (cover% sizePos) _
      omega
end Problem5.Work.Q110CoverageSixteen
