import Problem5.Work.Q038SourceSemantics
import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q110FiniteTyping

open Omega
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)

/-! A partial, sound Curry-style System F type assignment for small closed subjects. -/

private inductive Scheme where
  | bot | ident | first | firstThree
  | const (out : Scheme)
  | arr (dom cod : Scheme)
  deriving DecidableEq

private def Scheme.code : Scheme → Ty
  | .bot => .all .star (.var 0)
  | .ident => .all .star (.arr (.var 0) (.var 0))
  | .first => .all .star (.arr (.var 0) (.all .star (.arr (.var 0) (.var 1))))
  | .firstThree => .all .star (.arr (.var 0) (.all .star (.arr (.var 0) (.all .star (.arr (.var 0) (.var 2))))))
  | .const b => .all .star (.arr (.var 0) b.code)
  | .arr a b => .arr a.code b.code

private theorem codeRen (a : Scheme) (r : Nat → Nat) : a.code.rename r = a.code := by
  induction a generalizing r <;> simp [Scheme.code, Ty.rename, upRen, *]

private theorem codeSub (a : Scheme) (s : Nat → Ty) : a.code.subst s = a.code := by
  induction a generalizing s <;> simp [Scheme.code, Ty.subst, liftSub, Ty.rename, *]

private theorem kindCode (a : Scheme) : HasKind d a.code .star := by
  induction a generalizing d with
  | bot => exact .all (.var rfl)
  | ident => exact .all (.arr (.var rfl) (.var rfl))
  | first => exact .all (.arr (.var rfl) (.all (.arr (.var rfl) (.var rfl))))
  | firstThree => exact .all (.arr (.var rfl) (.all (.arr (.var rfl) (.all (.arr (.var rfl) (.var rfl))))))
  | const _ ih => exact .all (.arr (.var rfl) ih)
  | arr _ _ ha hb => exact .arr ha hb

private abbrev Typed (d : List Kind) (g : List Scheme) (m : Term) (s : Scheme) :=
  HasType d (g.map Scheme.code) m s.code

private theorem projectionI : HasType d g Term.identity Scheme.ident.code :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem projectionK : HasType d g Term.kestrel Scheme.first.code :=
  .gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))

private theorem projectionThree : HasType d g (.lam (.lam (.lam (.var 2)))) Scheme.firstThree.code :=
  .gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))))

private theorem lookup (found : g[i]? = some a) : Typed d g (.var i) a :=
  .var (by simp [List.getElem?_map, found]) (kindCode a)

private theorem keepUnused (h : HasType d g m a) (zero : Q031FixedObserver.occurrences i m = 0)
    (same : ∀ j, j ≠ i → w[j]? = g[j]?) : HasType d w m a := by
  induction h generalizing w i with
  | var loc ka =>
    simp only [Q031FixedObserver.occurrences] at zero
    exact .var ((same _ (by split at zero <;> omega)).trans loc) ka
  | lam ka _ ih =>
    apply HasType.lam ka
    apply ih (i := i+1) zero
    intro j ne
    cases j with
    | zero => rfl
    | succ j => exact same j (by omega)
  | app _ _ hf hu =>
    change _ + _ = 0 at zero
    exact .app (hf (by omega) same) (hu (by omega) same)
  | gen _ ih =>
    apply HasType.gen
    apply ih zero
    intro j ne
    simp [List.getElem?_map, same j ne]
  | inst _ ka ih => exact .inst (ih zero same) ka
  | conv _ eq ka ih => exact .conv (ih zero same) eq ka

private theorem ignoredBinder (hb : Typed (.star :: d) (.bot :: g) b a)
    (zero : Q031FixedObserver.occurrences 0 b = 0) : Typed d g (.lam b) (.const a) := by
  apply HasType.gen
  apply HasType.lam (.var rfl)
  apply keepUnused hb zero
  intro j ne
  cases j with
  | zero => contradiction
  | succ j =>
    simp [List.getElem?_map, Function.comp_def, codeRen]
private def accepts (a dom : Scheme) : Bool :=
  a == dom || match a, dom with
    | .bot, _ => true
    | .ident, .arr x y => x == y
    | .const b, .arr _ y => b == y
    | .first, .arr x y => y == .const x
    | .firstThree, .arr x y => y == .const (.const x)
    | _, _ => false

private theorem bottomAt (h : Typed d g m .bot) (want : Scheme) : Typed d g m want :=
  HasType.inst h (kindCode want)

private theorem idAt (h : Typed d g m .ident) (x : Scheme) : Typed d g m (.arr x x) :=
  HasType.inst h (kindCode x)

private theorem constAt (h : Typed d g m (.const b)) (x : Scheme) : Typed d g m (.arr x b) := by
  simpa [Typed, Scheme.code, instantiate, Ty.subst, codeSub] using HasType.inst h (kindCode x)

private theorem firstAt (h : Typed d g m .first) (x : Scheme) : Typed d g m (.arr x (.const x)) := by
  simpa [Typed, Scheme.code, instantiate, Ty.subst, liftSub, codeRen] using HasType.inst h (kindCode x)

private theorem firstThreeAt (h : Typed d g m .firstThree) (x : Scheme) :
    Typed d g m (.arr x (.const (.const x))) := by
  simpa [Typed, Scheme.code, instantiate, Ty.subst, liftSub, codeRen] using HasType.inst h (kindCode x)

private theorem acceptsSound (ha : Typed d g m a) (ok : accepts a dom = true) : Typed d g m dom := by
  unfold accepts at ok
  rcases Bool.or_eq_true_iff.mp ok with same | special
  · simpa [beq_iff_eq.mp same] using ha
  · cases a <;> cases dom <;> simp_all only [Bool.false_eq_true, beq_iff_eq]
    all_goals first | exact bottomAt ha _ | exact idAt ha _ | exact constAt ha _ | exact firstAt ha _ | exact firstThreeAt ha _

private def applyResult : Scheme → Scheme → Option Scheme
  | .bot, _ => some .bot
  | .ident, a => some a
  | .first, a => some (.const a)
  | .firstThree, a => some (.const (.const a))
  | .const b, _ => some b
  | .arr dom cod, a => if accepts a dom then some cod else none

private theorem applySound (hf : Typed d g f s) (ha : Typed d g u a)
    (h : applyResult s a = some b) : Typed d g (.app f u) b := by
  cases s with
  | bot => cases h; exact .app (bottomAt hf (.arr a .bot)) ha
  | ident => cases h; exact .app (idAt hf a) ha
  | first => cases h; exact .app (firstAt hf a) ha
  | firstThree => cases h; exact .app (firstThreeAt hf a) ha
  | const _ => cases h; exact .app (constAt hf a) ha
  | arr dom cod =>
    simp only [applyResult] at h
    split at h
    next ok => cases h; exact .app hf (acceptsSound ha ok)
    next => contradiction

/-- Type constant functions polymorphically whenever their binder is unused. -/
private def lambdaResult (b : Term) (body : Option Scheme) : Option Scheme :=
  if b = .var 0 then some .ident
  else if b = .lam (.var 1) then some .first
  else if b = .lam (.lam (.var 2)) then some .firstThree
  else if Q031FixedObserver.occurrences 0 b = 0 then body.map Scheme.const
  else body.map (.arr .bot)

private theorem lambdaSound (hb : ∀ {e} a, body = some a → Typed e (.bot :: g) b a)
    (found : lambdaResult b body = some s) : Typed d g (.lam b) s := by
  unfold lambdaResult at found
  split at found
  next eq => subst b; cases found; exact projectionI
  next =>
    split at found
    next eq => subst b; cases found; exact projectionK
    next =>
      split at found
      next eq => subst b; cases found; exact projectionThree
      next =>
        cases loc : body with
        | none => simp [loc] at found
        | some a =>
          split at found
          next zero => simp [loc] at found; subst s; exact ignoredBinder (hb _ loc) zero
          next => simp [loc] at found; subst s; exact .lam (kindCode .bot) (hb _ loc)
private def infer : Nat → List Scheme → Term → Option Scheme
  | 0, _, _ => none
  | _+1, g, .var i => g[i]?
  | n+1, g, .lam b => lambdaResult b (infer n (.bot :: g) b)
  | n+1, g, .app f u => do
    let a ← infer n g u
    match f with
    | .lam b => infer n (a :: g) b
    | _ => applyResult (← infer n g f) a

private theorem inferSound (fuel : Nat) (h : infer fuel g m = some s) : Typed d g m s := by
  induction fuel generalizing d g m s with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | var i => exact lookup h
    | lam b => exact lambdaSound (fun _ res => ih res) h
    | app f u =>
      cases arg : infer n g u with
      | none => simp [infer, arg] at h
      | some a =>
        have ha : Typed d g u a := ih arg
        cases f with
        | lam b =>
          have hb : Typed d (a :: g) b s := ih (by simpa [infer, arg] using h)
          exact .app (.lam (kindCode a) hb) ha
        | var i =>
          cases fn : infer n g (.var i) with
          | none => simp [infer, arg, fn] at h
          | some z => exact applySound (ih fn) ha (by simpa [infer, arg, fn] using h)
        | app f v =>
          cases fn : infer n g (.app f v) with
          | none => simp [infer, arg, fn] at h
          | some z => exact applySound (ih fn) ha (by simpa [infer, arg, fn] using h)

private def selfRoot : Term → Term → Bool
  | .var i, .var j => i == j
  | _, _ => false

private def selfCall : Term → Bool
  | .var _ => false
  | .lam b => selfCall b
  | .app f u => selfRoot f u || selfCall f || selfCall u

private theorem rootClear (eqs : Q038SourceSemantics.Equations g (.app f u) t) :
    selfRoot f u = false := by
  cases f <;> cases u <;> try rfl
  rename_i i j
  change (i == j) = false
  by_cases same : i = j
  · subst j
    obtain ⟨_, fn, arg⟩ := eqs
    exact False.elim (Q038SourceSemantics.noInputLoop (Option.some.inj (arg.symm.trans fn)))
  · exact beq_eq_false_iff_ne.mpr same

private theorem selfClear (eqs : Q038SourceSemantics.Equations g m t) : selfCall m = false := by
  induction m generalizing g t with
  | var => rfl
  | lam b ih => obtain ⟨_, _, _, body⟩ := eqs; exact ih body
  | app f u hf hu =>
    have root := rootClear eqs
    obtain ⟨_, fn, arg⟩ := eqs
    simp [selfCall, root, hf fn, hu arg]

/-- Exact size is the middle argument. Fuel makes structural termination explicit. -/
private def terms : Nat → Nat → Nat → List Term
  | 0, _, _ => []
  | _+1, 0, _ => []
  | _+1, 1, depth => (List.range depth).map Term.var
  | fuel+1, size+2, depth =>
    (terms fuel (size+1) (depth+1)).map Term.lam ++
    (List.range (size+2)).flatMap fun i =>
      (terms fuel i depth).flatMap fun f => (terms fuel (size+1-i) depth).map (.app f)

private theorem nodesPos (m : Term) : 0 < nodes m := by
  cases m <;> simp [nodes]

private theorem listed (m : Term) (scope : InScope depth m) (fit : nodes m ≤ fuel) :
    m ∈ terms fuel (nodes m) depth := by
  induction m generalizing depth fuel with
  | var i =>
    cases fuel with
    | zero => simp [nodes] at fit
    | succ => exact List.mem_map.mpr ⟨i, List.mem_range.mpr scope, rfl⟩
  | lam b ih =>
    have pos := nodesPos b
    cases fuel with
    | zero => simp [nodes] at fit
    | succ fuel =>
      have enough : nodes b ≤ fuel := by simpa [nodes] using fit
      have member := ih scope enough
      cases n : nodes b with
      | zero => omega
      | succ n =>
        simp only [nodes, n, terms, List.mem_append, List.mem_map]
        exact Or.inl ⟨b, by simpa [n] using member, rfl⟩
  | app f u hf hu =>
    have pf := nodesPos f
    have pu := nodesPos u
    have size : nodes (.app f u) = nodes f + nodes u + 1 := rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨sf, su⟩ := scope
      obtain ⟨k, hk⟩ : ∃ k, nodes f + nodes u = k+1 := ⟨nodes f + nodes u - 1, by omega⟩
      rw [size, hk]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨nodes f, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
      refine ⟨f, hf sf (by omega), List.mem_map.mpr ⟨u, ?_, rfl⟩⟩
      have sub : k + 1 - nodes f = nodes u := by omega
      rw [sub]
      exact hu su (by omega)

/-- All raw terms of an exact size, with the given number of available variables. -/
def termsAt (depth size : Nat) : List Term := terms size size depth

theorem memTermsAt (scope : InScope d m) : m ∈ termsAt d (nodes m) :=
  listed m scope (Nat.le_refl _)

def covered (m : Term) : Bool := selfCall m || (infer (nodes m) [] m).isSome

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem coveredThroughNine : ((List.range 10).flatMap (fun n => terms 9 n 0)).all covered = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem coveredAtTen : (terms 10 10 0).all covered = true := by
  decide

theorem coveredSound (ok : covered m = true) (positive : Positive.Typable m) : Omega.Typable m := by
  obtain ⟨_, _, _, source⟩ := positive
  have clear := selfClear (Q038SourceSemantics.sourceEquations source (fun _ _ => False))
  simp only [covered, clear, Bool.false_or] at ok
  cases found : infer (nodes m) [] m with
  | none => simp [found] at ok
  | some s =>
    exact ⟨[], [], s.code, by simp, inferSound (d := []) (nodes m) found⟩

/-- Every closed positive-recursive typable term with at most nine nodes has an Fω typing. -/
theorem targetThroughNine (closed : InScope 0 m) (small : nodes m ≤ 9)
    (positive : Positive.Typable m) : Omega.Typable m := by
  have here : m ∈ (List.range 10).flatMap (fun n => terms 9 n 0) :=
    List.mem_flatMap.mpr ⟨nodes m, List.mem_range.mpr (by omega), listed m closed small⟩
  have ok := List.all_eq_true.mp coveredThroughNine m here
  exact coveredSound ok positive

theorem tenNodeLowerBound (closed : InScope 0 m) (positive : Positive.Typable m)
    (obstructed : ¬ Omega.Typable m) : 10 ≤ nodes m := by
  by_cases small : nodes m ≤ 9
  · exact False.elim (obstructed (targetThroughNine closed small positive))
  · omega

theorem targetThroughTen (closed : InScope 0 m) (small : nodes m ≤ 10)
    (positive : Positive.Typable m) : Omega.Typable m := by
  by_cases shorter : nodes m ≤ 9
  · exact targetThroughNine closed shorter positive
  have size : nodes m = 10 := by omega
  have here := listed m closed small
  rw [size] at here
  have ok := List.all_eq_true.mp coveredAtTen m here
  exact coveredSound ok positive

theorem elevenNodeLowerBound (closed : InScope 0 m) (positive : Positive.Typable m)
    (obstructed : ¬ Omega.Typable m) : 11 ≤ nodes m := by
  by_cases small : nodes m ≤ 10
  · exact False.elim (obstructed (targetThroughTen closed small positive))
  · omega

/-- Residual obligations for any given size after the certified partial type assignment. -/
def unresolvedAt (size : Nat) : List Term :=
  (terms size size 0).filter fun m => !covered m

/-- Any genuine closed separator occurs in the residual list at its own size. -/
theorem separatorListed (closed : InScope 0 m) (positive : Positive.Typable m)
    (obstructed : ¬ Omega.Typable m) : m ∈ unresolvedAt (nodes m) := by
  apply List.mem_filter.mpr
  refine ⟨listed m closed (Nat.le_refl _), ?_⟩
  cases hit : covered m with
  | false => rfl
  | true => exact False.elim (obstructed (coveredSound hit positive))

end Problem5.Work.Q110FiniteTyping
