import Problem5.Target

namespace Problem5.Work.Q002

/-- Replace each recursive binder by a proper-type universal. -/
def scheme : Positive.Ty → Omega.Ty
  | .var i => .var i
  | .arr a b => .arr (scheme a) (scheme b)
  | .mu b => .all .star (scheme b)

private theorem schemeRename (a : Positive.Ty) (r : Nat → Nat) :
    scheme (a.rename r) = (scheme a).rename r := by
  induction a generalizing r with
  | var => rfl
  | arr _ _ ha hb => simp [Positive.Ty.rename, Omega.Ty.rename, scheme, ha, hb]
  | mu _ hb => simp [Positive.Ty.rename, Omega.Ty.rename, scheme, hb]

private theorem schemeSubst (a : Positive.Ty) (s : Nat → Positive.Ty) :
    scheme (a.subst s) = (scheme a).subst (fun i => scheme (s i)) := by
  induction a generalizing s with
  | var => rfl
  | arr _ _ ha hb => simp [Positive.Ty.subst, Omega.Ty.subst, scheme, ha, hb]
  | mu _ hb =>
    simp only [Positive.Ty.subst, scheme, Omega.Ty.subst, hb]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ => exact schemeRename _ _

theorem schemeUnfold (b : Positive.Ty) :
    scheme (Positive.unfoldBody b) = Omega.instantiate (scheme b) (scheme (.mu b)) := by
  unfold Positive.unfoldBody Omega.instantiate
  rw [schemeSubst]
  congr 1
  funext i
  cases i <;> rfl

/-- Exactly the four retained source rules. In particular, unfold accepts any subject. -/
inductive UnfoldOnly : List Positive.Ty → Term → Positive.Ty → Prop where
  | var : g[i]? = some a → Positive.valid a = true → UnfoldOnly g (.var i) a
  | lam : Positive.valid a = true → UnfoldOnly (a :: g) m b → UnfoldOnly g (.lam m) (.arr a b)
  | app : UnfoldOnly g f (.arr a b) → UnfoldOnly g u a → UnfoldOnly g (.app f u) b
  | unfold : UnfoldOnly g m (.mu b) → UnfoldOnly g m (Positive.unfoldBody b)

theorem toPositive (h : UnfoldOnly g m a) : Positive.HasType g m a := by
  induction h with
  | var lookup ok => exact .var lookup ok
  | lam ok _ ih => exact .lam ok ih
  | app _ _ hf hu => exact .app hf hu
  | unfold _ ih => exact .unfold ih

/-- Number of outer constructor variables needed to scope the type. -/
private def width : Positive.Ty → Nat
  | .var i => i + 1
  | .arr a b => max (width a) (width b)
  | .mu b => width b - 1

private abbrev kinds (n : Nat) := List.replicate n Omega.Kind.star

private theorem schemeKind (a : Positive.Ty) {n : Nat} (fits : width a ≤ n) :
    Omega.HasKind (kinds n) (scheme a) .star := by
  induction a generalizing n with
  | var i =>
    have hi : i < n := fits
    exact .var (by simp [kinds, hi])
  | arr a b ha hb =>
    exact .arr (ha (Nat.le_trans (Nat.le_max_left ..) fits))
      (hb (Nat.le_trans (Nat.le_max_right ..) fits))
  | mu b hb =>
    simp only [width] at fits
    exact .all (hb (n := n+1) (by omega))

/-- A single finite kind context suffices for the entire tree, including both
    premises of each application. Larger contexts work as well. -/
theorem translate (h : UnfoldOnly g m a) :
    ∃ bound, ∀ n ≥ bound, Omega.HasType (kinds n) (g.map scheme) m (scheme a) := by
  induction h with
  | @var g i a lookup _ =>
    exact ⟨width a, fun _ fits => .var (by simp [lookup]) (schemeKind a fits)⟩
  | @lam a g m b _ _ ih =>
    obtain ⟨bound, body⟩ := ih
    exact ⟨max (width a) bound, fun n fits =>
      .lam (schemeKind a (Nat.le_trans (Nat.le_max_left ..) fits))
        (body n (Nat.le_trans (Nat.le_max_right ..) fits))⟩
  | app _ _ ihf ihu =>
    obtain ⟨left, fn⟩ := ihf
    obtain ⟨right, arg⟩ := ihu
    exact ⟨max left right, fun n fits =>
      .app (fn n (Nat.le_trans (Nat.le_max_left ..) fits))
        (arg n (Nat.le_trans (Nat.le_max_right ..) fits))⟩
  | @unfold g m b _ ih =>
    obtain ⟨bound, premise⟩ := ih
    refine ⟨max bound (width (.mu b)), fun n fits => ?_⟩
    rw [schemeUnfold]
    exact .inst (premise n (Nat.le_trans (Nat.le_max_left ..) fits))
      (schemeKind (.mu b) (Nat.le_trans (Nat.le_max_right ..) fits))

theorem unfoldOnlyTypable (h : UnfoldOnly g m a) : Omega.Typable m := by
  obtain ⟨bound, proof⟩ := translate h
  let n := max bound ((g.map width).max?.getD 0)
  refine ⟨kinds n, g.map scheme, scheme a, ?_, proof n (Nat.le_max_left ..)⟩
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  apply schemeKind
  exact Nat.le_trans (List.le_max?_getD_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)) (Nat.le_max_right ..)

/-- Allow folds on the path from the conclusion to the first application.
    The application and its two premises must belong to the unfold-only core. -/
inductive OuterFolds : List Positive.Ty → Term → Positive.Ty → Prop where
  | core : UnfoldOnly g m a → OuterFolds g m a
  | lam : Positive.valid a = true → OuterFolds (a :: g) m b → OuterFolds g (.lam m) (.arr a b)
  | fold : Positive.valid (.mu b) = true → OuterFolds g m (Positive.unfoldBody b) →
      OuterFolds g m (.mu b)
  | unfold : OuterFolds g m (.mu b) → OuterFolds g m (Positive.unfoldBody b)

/-- Recover a fold-free source typing, allowing its result type to change. -/
theorem dropOuterFolds (h : OuterFolds g m a) : ∃ b, UnfoldOnly g m b := by
  induction h with
  | core h => exact ⟨_, h⟩
  | lam ok _ ih =>
    obtain ⟨b, proof⟩ := ih
    exact ⟨_, .lam ok proof⟩
  | fold _ _ ih | unfold _ ih => exact ih

theorem outerFoldsTypable (h : OuterFolds g m a) : Omega.Typable m := by
  obtain ⟨_, core⟩ := dropOuterFolds h
  exact unfoldOnlyTypable core

private abbrev atom := Positive.Ty.var 0
private abbrev body := Positive.Ty.arr (.var 1) (.var 0)
private abbrev recTy := Positive.Ty.mu body
private abbrev oneStep := Positive.Ty.arr atom recTy
private abbrev context := [Positive.Ty.arr recTy (.arr recTy oneStep), recTy, atom]

/-- In context [h,x,a], h (x a) ((x a) a). -/
def twoDepths : Term :=
  let xa := Term.app (.var 1) (.var 2)
  .app (.app (.var 0) xa) (.app xa (.var 2))

theorem twoDepthsUnfoldOnly : UnfoldOnly context twoDepths oneStep := by
  have x : UnfoldOnly context (.var 1) recTy := .var rfl rfl
  have a : UnfoldOnly context (.var 2) atom := .var rfl rfl
  have h : UnfoldOnly context (.var 0) (.arr recTy (.arr recTy oneStep)) := .var rfl rfl
  have xa : UnfoldOnly context (.app (.var 1) (.var 2)) recTy := .app (.unfold x) a
  exact .app (.app h xa) (.app (.unfold xa) a)

theorem twoDepthsFolded : Positive.HasType context twoDepths recTy :=
  .fold (b := body) rfl (toPositive twoDepthsUnfoldOnly)

/-- The two occurrences of x can also instantiate directly at different types. -/
theorem twoDepthsOmega :
    Omega.HasType [.star] (context.map scheme) twoDepths (scheme oneStep) := by
  have sKind : Omega.HasKind [.star] (scheme recTy) .star := schemeKind recTy (n := 1) (by decide)
  have qKind : Omega.HasKind [.star] (scheme atom) .star := .var rfl
  have x : Omega.HasType [.star] (context.map scheme) (.var 1) (scheme recTy) := .var rfl sKind
  have a : Omega.HasType [.star] (context.map scheme) (.var 2) (scheme atom) := .var rfl qKind
  have h : Omega.HasType [.star] (context.map scheme) (.var 0)
      (scheme (.arr recTy (.arr recTy oneStep))) :=
    .var rfl (.arr sKind (.arr sKind (.arr qKind sKind)))
  have short : Omega.HasType _ _ (.var 1) (scheme oneStep) := .inst x sKind
  have long : Omega.HasType _ _ (.var 1) (.arr (scheme atom) (scheme oneStep)) :=
    .inst x (.arr qKind sKind)
  exact .app (.app h (.app short a)) (.app (.app long a) a)

/-- The minimal failed fold premise is a lookup, with no term constructors above it. -/
theorem variableFold : Positive.HasType [oneStep] (.var 0) recTy :=
  .fold (b := body) rfl (.var rfl rfl)

end Problem5.Work.Q002
