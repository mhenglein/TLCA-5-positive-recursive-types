import Problem5.Work.Q110CoverageSeventeen
import Problem5.Work.Q110Saturated

namespace Problem5.Work.Q110Erased
open Omega
open Q001Basis (InScope closeTerm)
open Q039LinearExpansion (Context nodes redex contract betaSub erasingExpansion)
open Q031FixedObserver (occurrences)
open Q110Head (Least)
open Q110Local (uses demand)
open Q110OuterCall (Outer Available closeSize)

local macro "reuse%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

def depth : Context → Nat
  | .hole => 0
  | .lam c => depth c + 1
  | .left c _ | .right _ c => depth c

private theorem cost (c : Context) (m : Term) : nodes m + depth c ≤ nodes (c.fill m) := by
  induction c <;> simp only [nodes,depth,Context.fill] <;> omega

private theorem smaller (c : Context) (lt : nodes n < nodes m) : nodes (c.fill n) < nodes (c.fill m) := by
  induction c <;> simp only [nodes,Context.fill] <;> omega

private theorem beta (c : Context) :
    Q013.Beta (c.fill (redex b u)) (c.fill (contract b u)) := by
  induction c with
  | hole => exact .root
  | lam _ ih => exact .lam ih
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

private def Back (k j : Nat) (m n : Term) :=
  ∀ {d g t}, HasType d g n t → Q015Reduction.Good d g →
    j+k ≤ g.length → Outer k j g → HasType d g m t

private theorem liftBack (c : Context) (h : Back k (j + depth c) m n) :
    Back k j (c.fill m) (c.fill n) := by
  intro d g t typed good len env
  generalize eq : c.fill n = w at typed
  induction typed generalizing c j with
  | gen _ ih =>
    apply HasType.gen
    apply ih c h (Q015Reduction.genGoodFull good _) (by simpa using len) _ eq
    intro i lo hi
    simp only [List.getElem?_map, env i lo hi]
    rfl
  | inst _ ka ih => exact .inst (ih c h good len env eq) ka
  | conv _ e ka ih => exact .conv (ih c h good len env eq) e ka
  | var loc ka =>
    cases c with
    | hole => simp only [Context.fill] at eq; subst n; exact h (.var loc ka) good len env
    | lam | left | right => cases eq
  | lam ka hb ih =>
    cases c with
    | hole => simp only [Context.fill] at eq; subst n; exact h (.lam ka hb) good len env
    | left | right => cases eq
    | lam c =>
      simp only [Context.fill,Term.lam.injEq] at eq
      rw [depth, show j+(depth c+1) = (j+1)+depth c by omega] at h
      exact .lam ka (ih c h (Q015Reduction.goodConsFull ka good) (by simp; omega)
        ((reuse% Q110OuterCall outerCons) env) eq)
  | app hf hu ihf ihu =>
    cases c with
    | hole => simp only [Context.fill] at eq; subst n; exact h (.app hf hu) good len env
    | lam => cases eq
    | left c _ =>
      simp only [Context.fill, Term.app.injEq] at eq
      obtain ⟨e,rfl⟩ := eq
      exact .app (ihf c h good len env e) hu
    | right _ c =>
      simp only [Context.fill, Term.app.injEq] at eq
      obtain ⟨rfl,e⟩ := eq
      exact .app hf (ihu c h good len env e)

/-- An erased operand cannot be available for every choice of local declarations. -/
theorem unavailable (c : Context) (h : Least (closeTerm k (c.fill (redex b u))))
    (zero : occurrences 0 b = 0) : ¬ Available k (depth c) u := by
  intro avail
  have back : Back k (depth c) (redex b u) (contract b u) := by
    intro d g t typed good len env
    obtain ⟨_,hu⟩ := avail d g good len env
    exact erasingExpansion zero hu typed
  have small : nodes (contract b u) < nodes (redex b u) := by
    have count := (reuse% Q039LinearExpansion nodesSub) b (betaSub u) 0
      (by intro j ne; cases j <;> simp_all [betaSub,nodes])
    change nodes (contract b u) + occurrences 0 b = nodes b + occurrences 0 b * nodes u at count
    rw [zero] at count
    change nodes (contract b u) < nodes b + 1 + nodes u + 1
    omega
  apply (reuse% Q110Head forbid) (show Least (closeTerm k (Q110Head.Frame.fill .hole (c.fill (redex b u)))) from h) (beta c) (smaller c small)
  have lifted : Back k 0 (c.fill (redex b u)) (c.fill (contract b u)) := liftBack (j := 0) (k := k) (m := redex b u) (n := contract b u) c (by rw [Nat.zero_add]; exact back)
  intro d g t typed good len env
  exact lifted typed good (by simpa using len) env

private theorem argument (c : Context) (typed : Positive.HasType g (c.fill (.app f u)) a)
    (ok : ∀ t ∈ g, Positive.valid t = true) :
    ∃ t, Positive.HasType [] (closeTerm (depth c + g.length) u) t := by
  generalize eq : c.fill (.app f u) = w at typed
  induction typed generalizing c with
  | var => cases c <;> cases eq
  | lam valid _ ih =>
    cases c with
    | hole | left | right => cases eq
    | lam c =>
      simp only [Context.fill,Term.lam.injEq] at eq
      have sub := ih c (by simpa using And.intro valid ok) eq
      simpa [depth,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sub
  | app _ hu left right =>
    cases c with
    | hole => cases eq; simpa [depth] using Q001Basis.closePositive hu ok
    | lam => cases eq
    | left c _ => exact left c ok (Term.app.inj eq).1
    | right _ c => exact right c ok (Term.app.inj eq).2
  | fold _ _ ih | unfold _ ih => exact ih c ok eq

theorem necessary (c : Context) (h : Least (closeTerm k (c.fill (redex b u))))
    (zero : occurrences 0 b = 0) :
    uses (depth c) 0 u = true ∧ demand (depth c) 0 false u = true := by
  obtain ⟨g,_,len,ok,hg⟩ := (reuse% Q110OuterCall openSource) h.closed h.sep.1
  obtain ⟨a,ha⟩ := argument (f := .lam b) (u := u) c hg ok
  rw [len] at ha
  have cl := Q001Basis.scopeOfPositive ha
  have sc := (reuse% Q110Local scope) cl
  have forbidden := unavailable c h zero
  constructor
  · cases yes : uses (depth c) 0 u with
    | true => rfl
    | false =>
      exfalso
      apply forbidden
      apply (reuse% Q110Local independent) sc _ yes
      apply Classical.byContradiction
      intro bad
      have le := h.least _ cl ⟨⟨[],a,by simp,ha⟩,bad⟩
      rw [closeSize,closeSize] at le
      have bound := cost c (redex b u)
      simp only [redex,nodes] at bound le
      omega
  · cases yes : demand (depth c) 0 false u with
    | true => rfl
    | false =>
      exfalso
      apply forbidden
      intro d w good bound outer
      obtain ⟨_,proof,_⟩ := (reuse% Q110Local normal)
        (show InScope (0+depth c+k) u from by simpa using sc) yes good (by omega) (by intro i hi out; exact outer i (by omega) (by omega))
      exact ⟨_,proof⟩

private abbrev Good := reuse% Q110CoverageSeventeen Good
private theorem left (h : Good k l (.app f u)) : Good k l f :=
  (reuse% Q110CoverageSeventeen Good.left) h
private theorem right (h : Good k l (.app f u)) : Good k l u :=
  (reuse% Q110CoverageSeventeen Good.right) h
private theorem body (h : Good k l (.lam b)) : Good k (l+1) b :=
  (reuse% Q110CoverageSeventeen Good.body) h
private theorem pos (m : Term) : 0 < nodes m := by cases m <;> simp [nodes]

private theorem one (sz : nodes m = 1) : ∃ i, m = .var i := by
  cases m with
  | var i => exact ⟨_,rfl⟩
  | lam b => rw [nodes] at sz; have := pos b; omega
  | app f u => rw [nodes] at sz; have := pos f; omega

private theorem twice (sz : nodes m = 2) : ∃ i, m = .lam (.var i) := by
  cases m with
  | var i => rw [nodes] at sz; omega
  | lam b =>
    rw [nodes] at sz
    obtain ⟨i,rfl⟩ := one (m := b) (by omega)
    exact ⟨_,rfl⟩
  | app f u => rw [nodes] at sz; have := pos f; have := pos u; omega

/-- With one local variable, a three-node application must call that
variable on a prefix variable. The other shape is a double lambda. -/
private theorem three (g : Good k 1 m) (sz : nodes m = 3) (use : 0 < occurrences 0 m) :
    m = .lam (.lam (.var 2)) ∨ ∃ j, j < k ∧ m = .app (.var 0) (.var (j+1)) := by
  cases m with
  | var i => rw [nodes] at sz; omega
  | lam b =>
    rw [nodes] at sz
    obtain ⟨i,rfl⟩ := twice (m := b) (by omega)
    simp only [occurrences] at use
    split at use
    · subst i; exact .inl rfl
    · omega
  | app f u =>
    have := pos f
    have := pos u
    rw [nodes] at sz
    obtain ⟨i,rfl⟩ := one (m := f) (by omega)
    obtain ⟨j,rfl⟩ := one (m := u) (by omega)
    have bound : i < 1+k ∧ j < 1+k := (reuse% Q110CoverageSeventeen Good.sc) g
    cases i with
    | succ i =>
      have site : Q110Local.Site k 1 (.app (.var (i+1)) (.var j)) 1 (.var j) :=
        .here (by omega) bound.1
      have := ((reuse% Q110CoverageSeventeen Good.calls) g site).2
      contradiction
    | zero =>
      cases j with
      | zero => have := (reuse% Q110CoverageSeventeen Good.clear) g; contradiction
      | succ j => exact .inr ⟨j,by omega,rfl⟩

private theorem single (h : 0 < occurrences 0 (.var i)) : i = 0 := by
  simp only [occurrences] at h
  split at h <;> omega

private theorem classifyBody (g : Good k 1 b) (sz : nodes b = 5)
    (dup : 2 ≤ occurrences 0 b) (noErase : ∀ i j, b ≠ .app (.lam (.var i)) (.lam (.var j)) ∨ i = 0) :
    ∃ j, j < k ∧ b = .app (.var 0) (.app (.var 0) (.var (j+1))) := by
  cases b with
  | var => rw [nodes] at sz; omega
  | lam b =>
    have large := (reuse% Q110CoverageSeventeen two) (body g)
      (show 2 ≤ occurrences (0+1) b from dup)
    rw [nodes] at sz
    omega
  | app f u =>
    rw [nodes] at sz
    rw [occurrences] at dup
    have pf := pos f
    have pu := pos u
    have lf : occurrences 0 f < 2 := by
      apply Nat.lt_of_not_ge; intro many
      have := (reuse% Q110CoverageSeventeen two) (left g) many
      omega
    have lu : occurrences 0 u < 2 := by
      apply Nat.lt_of_not_ge; intro many
      have := (reuse% Q110CoverageSeventeen two) (right g) many
      omega
    have clear := (reuse% Q110CoverageSeventeen Good.clear) g
    have cuts := (reuse% Q110CoverageSeventeen Good.normal) g
    have splitSize : nodes f = 1 ∨ nodes f = 2 ∨ nodes f = 3 := by omega
    rcases splitSize with a | a | a
    · obtain ⟨i,rfl⟩ := one a
      obtain rfl := single (i := i) (by omega)
      rcases three (right g) (by omega) (by omega) with rfl | ⟨j,hj,rfl⟩
      · contradiction
      · exact ⟨_,hj,rfl⟩
    · obtain ⟨i,rfl⟩ := twice a
      obtain ⟨j,rfl⟩ := twice (m := u) (by omega)
      have eq := (noErase i j).resolve_left (fun neq => neq rfl)
      subst i
      contradiction
    · obtain ⟨i,rfl⟩ := one (m := u) (by omega)
      obtain rfl := single (i := i) (by omega)
      rcases three (left g) a (by omega) with rfl | ⟨j,_,rfl⟩ <;> contradiction

private def prefixCtx (k : Nat) (c : Context) : Context :=
  match k with
  | 0 => c
  | n+1 => prefixCtx n (.lam c)

private theorem fill (k : Nat) (c : Context) (m : Term) :
    (prefixCtx k c).fill m = closeTerm k (c.fill m) := by
  induction k generalizing c with
  | zero => rfl
  | succ n ih => exact ih (.lam c)

/-- A six-node operator forces a particular prefix argument. Its operand
cannot be either of the two projections covered by C178. -/
theorem six (h : Least (closeTerm k (.app f u))) (sz : nodes f = 6) :
    ∃ j, j < k ∧ f = .lam (.app (.var 0) (.app (.var 0) (.var (j+1)))) ∧
      u ≠ Term.identity ∧ u ≠ Term.kestrel := by
  have g := (reuse% Q110CoverageSeventeen initial) h
  have p := Q110Head.required h
  rw [Q110Head.passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at p
  cases f with
  | var => rw [nodes] at sz; omega
  | app a b =>
    have pass := p.1.2
    rw [Q110Head.passes.eq_def, Bool.and_eq_true, Bool.and_eq_true] at pass
    have keep : Q110Sixteen.operator a = true := by
      cases a <;> first | exact pass.1.1 | exact (Bool.and_eq_true_iff.mp pass.1.1).1
    have := (reuse% Q110CoverageSeventeen six) (left (left g)) pass.1.2 keep
    rw [nodes] at sz
    omega
  | lam b =>
    have dup : 2 ≤ occurrences 0 b := of_decide_eq_true (Bool.and_eq_true_iff.mp p.1.1).1
    have ne : ∀ i j, b ≠ .app (.lam (.var i)) (.lam (.var j)) ∨ i = 0 := by
      intro i j
      by_cases eq : i = 0
      · exact .inr eq
      left
      intro e
      subst b
      have zero : occurrences 0 (.var i) = 0 := by simp [occurrences,Ne.symm eq]
      have := (necessary (b := .var i) (u := .lam (.var j)) (.left (.lam .hole) u) h zero).2
      contradiction
    obtain ⟨j,hj,rfl⟩ := classifyBody (body (left g)) (by rw [nodes] at sz; omega) dup ne
    have avoid : ∀ q : Q110Saturated.Projection, u ≠ q.term := by
      intro q e
      subst u
      have := Q110Saturated.bareRequired (prefixCtx k .hole) q
        (b := .app (.var 0) (.app (.var 0) (.var (j+1)))) (by rw [fill]; exact h)
      contradiction
    exact ⟨j,hj,rfl,avoid .I,avoid .K⟩

theorem emptyPrefix (h : Least (.app f u)) : 7 ≤ nodes f := by
  have := Q110CoverageSeventeen.firstOperator (k := 0) h
  by_cases eq : nodes f = 6
  · obtain ⟨_,lt,_⟩ := six (k := 0) h eq
    omega
  · omega

end Problem5.Work.Q110Erased
