import Problem5.Work.Q110SixteenCuts
import Problem5.Work.Q110Local
import Problem5.Work.Q110Spine
import Problem5.Work.Q118CoverageLookup

namespace Problem5.Work.Q110CoverageSeventeen
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (nodes)
open Q031FixedObserver (occurrences)
open Q110Head (Least passes nonvariable)
open Q110Spine (forbidden conflict head)
open Q110SixteenCuts (cut reducible)
open Q110Local (Site uses demand)
open Q115ShapeTyping (Shape shape)
open Q115ShapeCover (size sizeShape)
open Q118CoverageDepth (depth depthSound)

/-- Necessary tests inherited by every subtree, with k prefix binders
and l binders local to the first application. -/
private structure Good (k l : Nat) (m : Term) : Prop where
  sc : InScope (l+k) m
  clear : forbidden m = false
  normal : cut m = false
  calls : ∀ {j u}, Site k l m j u → uses j 0 u = true ∧ demand j 0 false u = true

private theorem initial (h : Least (closeTerm k m)) : Good k 0 m := by
  have aux : InScope k m ∧ forbidden m = false ∧ cut m = false := by
    induction k generalizing m with
    | zero => exact ⟨h.closed,Q110Spine.necessary h.sep.1,Q110SixteenCuts.necessary h⟩
    | succ _ ih => exact ih (m := .lam m) h
  exact ⟨by simpa using aux.1,aux.2.1,aux.2.2,Q110Local.necessary h⟩

private theorem Good.body (g : Good k l (.lam b)) : Good k (l+1) b :=
  ⟨by simpa [InScope,Nat.add_right_comm] using g.sc, g.clear, g.normal, fun s => g.calls (.lam s)⟩

private theorem Good.left (g : Good k l (.app f u)) : Good k l f :=
  ⟨g.sc.1, (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp g.clear).1).2,
   (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp g.normal).1).2, fun s => g.calls (.left s)⟩

private theorem Good.right (g : Good k l (.app f u)) : Good k l u :=
  ⟨g.sc.2, (Bool.or_eq_false_iff.mp g.clear).2, (Bool.or_eq_false_iff.mp g.normal).2,
   fun s => g.calls (.right s)⟩

private def skip (l : Nat) (f u : Term) : Bool :=
  conflict (head f) (head u) ||
    match f with
    | .var i => decide (l ≤ i) && !(uses l 0 u && demand l 0 false u)
    | .lam b => reducible b u
    | .app _ _ => false

private theorem Good.keep (g : Good k l (.app f u)) : skip l f u = false := by
  apply Bool.or_eq_false_iff.mpr
  refine ⟨(Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp g.clear).1).1,?_⟩
  cases f with
  | lam => exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp g.normal).1).1
  | app => rfl
  | var i =>
    by_cases hi : l ≤ i
    · obtain ⟨a,b⟩ := g.calls (.here hi g.sc.1)
      simp [a,b]
    · simp [hi]

private def leaves : Shape → Nat
  | .var => 1
  | .lam b => leaves b
  | .app f u => leaves f + leaves u

private theorem count (m : Term) (i : Nat) : occurrences i m ≤ leaves (shape m) := by
  induction m generalizing i with
  | var j => simp [occurrences, shape, leaves]; split <;> decide
  | lam b ih => exact ih (i+1)
  | app f u left right => exact Nat.add_le_add (left i) (right i)

/-- A duplicator needs at least five body nodes. With two leaves at
distance at most one lambda apart we get a spine conflict or an alias. -/
private theorem two (g : Good k l m) (dup : 2 ≤ occurrences i m) : 5 ≤ nodes m := by
  induction m generalizing l i with
  | var j => simp only [occurrences] at dup; split at dup <;> omega
  | lam b ih =>
    have := ih g.body (i := i+1) dup
    rw [nodes]; omega
  | app f u left right =>
    rw [nodes]
    by_cases small : nodes f + nodes u ≤ 3
    · have tiny (t : Term) (ht : nodes t ≤ 2) : t = .var i ∨ t = .lam (.var (i+1)) ∨ occurrences i t = 0 := by
        have pos (a : Term) : 1 ≤ nodes a := by cases a <;> simp [nodes]
        cases t with
        | var j => by_cases eq : i = j <;> simp [occurrences,eq,Ne.symm]
        | app a b => rw [nodes] at ht; have := pos a; have := pos b; omega
        | lam b =>
          rw [nodes] at ht
          cases b with
          | var j => by_cases eq : i+1 = j <;> simp [occurrences,eq,Ne.symm]
          | lam a => rw [nodes] at ht; have := pos a; omega
          | app a b => rw [nodes] at ht; have := pos a; omega
      have pf : 1 ≤ nodes f := by cases f <;> simp [nodes]
      have pu : 1 ≤ nodes u := by cases u <;> simp [nodes]
      rw [occurrences] at dup
      have lf : occurrences i f ≠ 0 := by
        intro z
        have := right g.right (i := i) (by omega)
        omega
      have lu : occurrences i u ≠ 0 := by
        intro z
        have := left g.left (i := i) (by omega)
        omega
      rcases tiny f (by omega) with h | h | eq
      case inr.inr => contradiction
      all_goals subst f
      all_goals rcases tiny u (by omega) with rfl | rfl | eq
      all_goals first | exact False.elim (lu eq) | (simp [nodes] at small; done) |
        have := g.keep; simp [skip,head,Q110Spine.bind,conflict,reducible,nonvariable] at this
    · omega

/-- Demand at least n occurrences of the designated binder at depth l−1.
After filling the left child we know exactly how many are still needed. -/
private def inner (k l n : Nat) : Shape → (Term → Bool) → Bool
  | .var, test =>
      if n == 0 then (List.range (l+k)).all fun i => test (.var i)
      else decide (1 < n) || test (.var (l-1))
  | .lam b, test => inner k (l+1) n b fun a => test (.lam a)
  | .app f u, test =>
      inner k l (n - leaves u) f fun a =>
        inner k l (n - occurrences (l-1) a) u fun b =>
          skip l a b || test (.app a b)

private theorem innerAll (g : Good k l m) (pos : 0 < l) (need : n ≤ occurrences (l-1) m)
    (checked : inner k l n (shape m) test = true) : test m = true := by
  induction m generalizing l n test with
  | var i =>
    rw [shape, inner] at checked
    split at checked
    · exact List.all_eq_true.mp checked i (List.mem_range.mpr g.sc)
    · rename_i ne
      have nn := of_decide_eq_false (show decide (n = 0) = false by simpa using ne)
      simp only [occurrences] at need
      split at need
      · rename_i eq
        rw [← eq]
        simpa [show ¬1 < n by omega] using checked
      · omega
  | lam b ih =>
    rw [occurrences, show l-1+1=l by omega] at need
    exact ih g.body (by omega) (n := n) (by simpa using need) (test := fun t => test (.lam t)) checked
  | app f u left right =>
    rw [occurrences] at need
    have bound := count u (l-1)
    have a := left g.left pos (n := n-leaves (shape u)) (by omega)
      (test := fun t => inner k l (n-occurrences (l-1) t) (shape u)
        fun b => skip l t b || test (.app t b)) checked
    have b := right g.right pos (n := n-occurrences (l-1) f) (by omega)
      (test := fun b => skip l f b || test (.app f b)) a
    simpa [g.keep] using b

private def surface (k : Nat) (op : Bool) : Shape → (Term → Bool) → Bool
  | .var, test => (List.range k).all fun i => test (.var i)
  | .lam b, test => inner k 1 (if op then 2 else 0) b fun a => test (.lam a)
  | .app f u, test => surface k true f fun a =>
      surface k false u fun b => conflict (head a) (head b) || test (.app a b)

private theorem surfaceAll (g : Good k 0 m) (p : passes m = true)
    (dup : op = true → Q110Sixteen.operator m = true)
    (checked : surface k op (shape m) test = true) : test m = true := by
  induction m generalizing op test with
  | var i => exact List.all_eq_true.mp checked i (List.mem_range.mpr (by simpa [InScope] using g.sc))
  | lam b =>
    apply innerAll g.body (by decide) (test := fun a => test (.lam a)) _ checked
    cases op
    · exact Nat.zero_le _
    · exact of_decide_eq_true (dup rfl)
  | app f u left right =>
    rw [passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at p
    have allow : Q110Sixteen.operator f = true := by
      cases f <;> first | exact p.1.1 | exact (Bool.and_eq_true_iff.mp p.1.1).1
    have a := left g.left p.1.2 (op := true) (fun _ => allow)
      (test := fun t => surface k false (shape u) fun b =>
        conflict (head t) (head b) || test (.app t b)) checked
    have b := right g.right p.2 (op := false) (by simp)
      (test := fun b => conflict (head f) (head b) || test (.app f b)) a
    have clear := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp g.clear).1).1
    simpa [clear] using b

/-- The local lower bound applies even below other redexes. -/
theorem duplicateSize (c : Q039LinearExpansion.Context)
    (h : Least (c.fill m)) (dup : 2 ≤ occurrences i m) : 5 ≤ nodes m := by
  have root := initial (k := 0) (m := c.fill m) h
  suffices aux : ∀ (a : Q039LinearExpansion.Context) l, Good 0 l (a.fill m) → 5 ≤ nodes m from
    aux c 0 root
  intro a
  induction a with
  | hole => intro l g; exact two g dup
  | lam _ ih => intro l g; exact ih _ g.body
  | left _ _ ih => intro l g; exact ih _ g.left
  | right _ _ ih => intro l g; exact ih _ g.right

private theorem positiveSize (m : Term) : 0 < nodes m := by cases m <;> simp [nodes]

private theorem six (g : Good k 0 m) (p : passes m = true)
    (op : Q110Sixteen.operator m = true) : 6 ≤ nodes m := by
  induction m with
  | var => contradiction
  | lam b =>
    have := two g.body (i := 0) (of_decide_eq_true op)
    rw [nodes]; omega
  | app f u left _ =>
    rw [passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at p
    have keep : Q110Sixteen.operator f = true := by
      cases f <;> first | exact p.1.1 | exact (Bool.and_eq_true_iff.mp p.1.1).1
    have := left g.left p.1.2 keep
    rw [nodes]; omega

/-- Below the prefix and before another lambda, every application
has an operator of size at least six. -/
theorem firstOperator (h : Least (closeTerm k (.app f u))) : 6 ≤ nodes f := by
  have p := Q110Head.required h
  rw [passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at p
  apply six (initial h).left p.1.2
  cases f <;> first | exact p.1.1 | exact (Bool.and_eq_true_iff.mp p.1.1).1

private def viable (outside : Bool) : Shape → Bool
  | .var => true
  | .lam b => viable false b
  | .app f u =>
    (match f with
    | .var => !outside
    | .lam _ => (match u with | .var => false | _ => true) &&
        (!outside || decide (6 ≤ size f))
    | .app _ _ => true) && viable outside f && viable outside u

private theorem viableOf (g : Good k l m)
    (p : outside = true → l = 0 ∧ passes m = true) : viable outside (shape m) = true := by
  induction m generalizing l outside with
  | var => rfl
  | lam b ih => exact ih g.body (by simp)
  | app f u left right =>
    rw [passes.eq_def,Bool.and_eq_true,Bool.and_eq_true] at p
    rw [shape, viable.eq_def,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_,left g.left (fun eq => ⟨(p eq).1,(p eq).2.1.2⟩)⟩,
      right g.right (fun eq => ⟨(p eq).1,(p eq).2.2⟩)⟩
    cases f with
    | app => rfl
    | var => cases outside with
      | false => rfl
      | true => exact Bool.noConfusion (p rfl).2.1.1
    | lam b =>
      cases u with
      | var =>
        have := g.keep
        simp [skip,reducible,nonvariable] at this
      | _ =>
        cases outside with
        | false => rfl
        | true =>
          have eq := (p rfl).1
          subst l
          have minSize := six g.left (p rfl).2.1.2 (Bool.and_eq_true_iff.mp (p rfl).2.1.1).1
          simpa [shape,sizeShape, size, nodes] using minSize

local macro "cover%" id:ident : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore `Problem5.Work.Q115ShapeCover
    (`Problem5.Work.Q115ShapeCover ++ id.getId))

private abbrev shapes := cover% shapes
private abbrev closeShape := cover% closeShape

def bodies (k i : Nat) : List Shape :=
  if 6 ≤ i ∧ k+i < 16 ∧ (0 < k ∨ k+i+1 < 16) then
    let j := 16-k-i
    let fs := (shapes i i).filter fun f => viable true f &&
      match f with
      | .var => false
      | .lam _ => decide (1 < j)
      | .app _ _ => true
    fs.flatMap fun f => ((shapes j j).filter (viable true)).map (.app f)
  else []

def check (test : Term → Bool) (k : Nat) (s : Shape) : Bool :=
  (depth 0 (closeShape k s)).isSome ||
    surface k false s (fun m => test (closeTerm k m))

private theorem close (k : Nat) (m : Term) : closeShape k (shape m) = shape (closeTerm k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ _ ih => exact ih (.lam m)

private theorem sound (h : Least (closeTerm k m)) (hit : check test k (shape m) = true) :
    Q110FiniteTyping.covered (closeTerm k m) = true ∨ test (closeTerm k m) = true := by
  rcases Bool.or_eq_true_iff.mp hit with easy | done
  · rw [close] at easy
    exact .inl (depthSound h.closed easy)
  · exact .inr (surfaceAll (initial h) (Q110Head.required h) (op := false) (by simp)
      (test := fun t => test (closeTerm k t)) done)

def bucket (test : Term → Bool) (k i : Nat) := (bodies k i).all (check test k)

theorem exhaust (rows : ∀ k i, k+1 < 16 → i < 16 → bucket test k i = true)
    (h : Least m) (sz : nodes m = 17) :
    Q110FiniteTyping.covered m = true ∨ test m = true := by
  suffices aux : ∀ v k, Least (closeTerm k v) → nodes (closeTerm k v) = 17 →
      Q110FiniteTyping.covered (closeTerm k v) = true ∨ test (closeTerm k v) = true from
    aux m 0 h sz
  intro v
  induction v with
  | var => intro _ least _; exact False.elim (Q110Head.notProjection least)
  | lam b ih => intro k least total; exact ih (k+1) least total
  | app f u _ _ =>
    intro k least total
    have g := initial least
    have pf := firstOperator least
    have pu := positiveSize u
    rw [Q110OuterCall.closeSize, nodes] at total
    have p := Q110Head.required least
    rw [passes.eq_def,Bool.and_eq_true,Bool.and_eq_true] at p
    have arg : 0 < k ∨ k+nodes f+1 < 16 := by
      cases u with
      | var i =>
        have sc : i < 0+k := g.sc.2
        omega
      | lam b => rw [nodes] at total; have := positiveSize b; omega
      | app a b => rw [nodes] at total; have := positiveSize a; omega
    have row := rows k (nodes f) (by omega) (by omega)
    apply sound least
    apply List.all_eq_true.mp row
    have cond : 6 ≤ nodes f ∧ k+nodes f < 16 ∧ (0 < k ∨ k+nodes f+1 < 16) := by omega
    have eq : 16-k-nodes f = nodes u := by omega
    simp only [shape,bodies,if_pos cond,eq,List.mem_flatMap,List.mem_map,List.mem_filter]
    refine ⟨shape f, ⟨?_, Bool.and_eq_true_iff.mpr
      ⟨viableOf g.left (fun _ => ⟨rfl,p.1.2⟩),?_⟩⟩,shape u,
      ⟨?_,viableOf g.right (fun _ => ⟨rfl,p.2⟩)⟩,rfl⟩
    · rw [← sizeShape]; exact (cover% inShapes) _ (Nat.le_refl _)
    · cases f with
      | var => exact p.1.1
      | app => rfl
      | lam =>
        change decide (1 < nodes u) = true
        apply decide_eq_true
        cases u with
        | var => exact Bool.noConfusion (Bool.and_eq_true_iff.mp p.1.1).2
        | lam b => rw [nodes]; have := positiveSize b; omega
        | app a b => rw [nodes]; have := positiveSize a; omega
    · rw [← sizeShape]; exact (cover% inShapes) _ (Nat.le_refl _)

end Problem5.Work.Q110CoverageSeventeen
