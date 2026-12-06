import Problem5.Work.Q089Rechoose
import Problem5.Work.Q055PushPeel

namespace Problem5.Work.Q089Numeral
open Omega
open Q010 (iterTerm numeral)
open Q055PushPeel (D stack)
private abbrev binary := Kind.arr .star (.arr .star .star)
private abbrev Family := Nat → Ty → Ty → Ty
private def ctor (i : Nat) : Family := fun depth x y => .app (.app (.var (i+depth)) x) y
private def fst : Family := fun _ x _ => x
private def snd : Family := fun _ _ y => y
private abbrev h (x : Ty) := Ty.arr D x

/-- One Fω method carries an increasing and a decreasing stack simultaneously.
    The binary constructor chooses which stack is observed at each use. -/
private def method (C : Family) (n : Nat) := Ty.all .star (.all .star
  (.arr (C 2 (.var 1) (stack n (.var 0))) (C 2 (stack n (.var 1)) (.var 0))))
def common (n : Nat) := Ty.all binary (.arr (method (ctor 0) 1) (method (ctor 0) n))

local macro "kinds" : tactic =>
  `(tactic| repeat' first | exact HasKind.var rfl | apply HasKind.all | apply HasKind.arr
                           | apply HasKind.abs | apply HasKind.app)

private theorem stackKind (n : Nat) (k : HasKind d x .star) : HasKind d (stack n x) .star := by
  induction n with
  | zero => exact k
  | succ n ih => exact .arr (by kinds) ih

private theorem stackRight (n : Nat) : stack n (h x) = h (stack n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg h ih

private theorem stackSub (n : Nat) (s : Nat → Ty) : (stack n x).subst s = stack n (x.subst s) := by
  induction n with
  | zero => rfl
  | succ n ih => change Ty.arr D ((stack n x).subst s) = _; rw [ih]; rfl

private theorem cancel (x y : Ty) : instantiate (x.rename Nat.succ) y = x := by
  unfold instantiate
  rw [Q006Confluence.tySR]
  exact Q006Confluence.tyIdentity _

private theorem opAt (op : HasType d g s (method (ctor i) 1))
    (kx : HasKind d x .star) (ky : HasKind d y .star) :
    HasType d g s (.arr (ctor i 0 x (h y)) (ctor i 0 (h x) y)) := by
  have terms := (op.inst kx).inst ky
  change HasType d g s (.arr (ctor i 0 (instantiate (x.rename Nat.succ) y) (h y))
    (ctor i 0 (h (instantiate (x.rename Nat.succ) y)) y)) at terms
  simpa only [cancel] using terms

private theorem repeatStep (n : Nat) (op : HasType d g s (method (ctor i) 1)) (kx : HasKind d x .star)
    (ky : HasKind d y .star) (zok : HasType d g z (ctor i 0 x (stack n y))) :
    HasType d g (iterTerm s z n) (ctor i 0 (stack n x) y) := by
  induction n generalizing y with
  | zero => exact zok
  | succ n ih =>
    apply HasType.app (opAt op (stackKind n kx) ky)
    change HasType d g z (ctor i 0 x (h (stack n y))) at zok
    exact ih (y := h y) (.arr (by kinds) ky) (by simpa only [stackRight] using zok)

private theorem methodKind (n : Nat) (entry : d[i]? = some binary) :
    HasKind d (method (ctor i) n) .star := by
  have loc : (Kind.star :: .star :: d)[i+2]? = some binary := entry
  apply HasKind.all; apply HasKind.all; apply HasKind.arr
  · exact .app (.app (.var loc) (.var rfl)) (stackKind n (.var rfl))
  · exact .app (.app (.var loc) (stackKind n (.var rfl))) (.var rfl)

private theorem commonKind (n : Nat) : HasKind d (common n) .star :=
  .all (.arr (methodKind 1 rfl) (methodKind n rfl))

/-- Every literal numeral has this one declaration supporting push and peel.
    The proof uses a type index of kind *→*→*. -/
theorem numeralCommon (n : Nat) : HasType d g (numeral n) (common n) := by
  apply HasType.gen
  apply HasType.lam (methodKind 1 rfl)
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam
    (HasKind.app (HasKind.app (HasKind.var (i := 2) rfl) (HasKind.var (i := 1) rfl))
      (stackKind n (HasKind.var (i := 0) rfl)))
  let ct := (ctor 2 0 (.var 1) (stack n (.var 0))) :: method (ctor 2) 1 ::
    (((g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ))
  have op : HasType (.star :: .star :: binary :: d) ct (.var 1) (method (ctor 2) 1) :=
    .var rfl (methodKind 1 rfl)
  have seed : HasType (.star :: .star :: binary :: d) ct (.var 0) (ctor 2 0 (.var 1) (stack n (.var 0))) :=
    .var rfl (.app (.app (.var rfl) (.var rfl)) (stackKind n (.var rfl)))
  exact repeatStep n op (.var rfl) (.var rfl) seed

private abbrev left := Ty.abs .star (.abs .star (.var 1))
private abbrev right := Ty.abs .star (.abs .star (.var 0))

private theorem projectLeft (a b : Ty) : Conv (.app (.app left a) b) a := by
  apply Conv.trans (Conv.app Conv.beta .refl)
  apply Conv.trans Conv.beta
  change Conv (instantiate (a.rename Nat.succ) b) a
  rw [cancel]
  exact .refl

private theorem projectRight (a b : Ty) : Conv (.app (.app right a) b) b :=
  .trans (.app .beta .refl) .beta

private theorem castLeft (v : HasType d g m (common n)) :
    HasType d g m (.arr (method fst 1) (method fst n)) := by
  have ty := v.inst (show HasKind d left binary by kinds)
  apply HasType.conv ty
  · simp only [method,ctor,instantiate,Ty.subst,stackSub]
    repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr | apply projectLeft | apply projectRight
  · apply HasKind.arr
    · kinds
    · exact .all (.all (.arr (.var rfl) (stackKind n (.var rfl))))

private theorem castRight (v : HasType d g m (common n)) :
    HasType d g m (.arr (method snd 1) (method snd n)) := by
  have ty := v.inst (show HasKind d right binary by kinds)
  apply HasType.conv ty
  · simp only [method,ctor,instantiate,Ty.subst,stackSub]
    repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr | apply projectLeft | apply projectRight
  · apply HasKind.arr
    · kinds
    · exact .all (.all (.arr (stackKind n (.var rfl)) (.var rfl)))

/-- Instantiating the binary constructor with a constant forgets the count and
    turns every common numeral declaration into an endomorphism at one fixed type. -/
abbrev constantMethod := Ty.all .star (.all .star (.arr D D))

theorem forgetCount (v : HasType d g m (common n)) :
    HasType d g m (.arr constantMethod constantMethod) := by
  let c := Ty.abs .star (.abs .star D)
  have base : HasKind d c binary := by kinds
  have proj (a b : Ty) : Conv (.app (.app c a) b) D :=
    .trans (.app .beta .refl) .beta
  apply HasType.conv (v.inst base)
  · simp only [method,ctor,instantiate,Ty.subst,stackSub,constantMethod]
    repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr | apply proj
  · kinds

private theorem kType : HasType d g Term.kestrel (method fst 1) :=
  .gen (.gen (.lam (.var rfl) (.lam (by kinds) (.var rfl (.var rfl)))))

private theorem pType (atA : g[i]? = some D) :
    HasType d g (.lam (.app (.var 0) (.var (i+1)))) (method snd 1) := by
  apply HasType.gen; apply HasType.gen; apply HasType.lam (HasKind.arr (by kinds) (.var rfl))
  apply HasType.app (HasType.var (i := 0) rfl (HasKind.arr (by kinds) (.var rfl)))
  apply HasType.var
  · simp [List.getElem?_map,atA]; rfl
  · kinds

/-- At one use of the bound numeral retain the first component. At the
    other use retain the second. Each projection is a genuine Fω type application. -/
theorem useAt (n : Nat) (input : HasType [] (D :: g) m (common n)) :
    HasType [] g (Q089Rechoose.use m) (.arr D (method fst n)) := by
  have km : HasKind [] (method snd n) .star := .all (.all (.arr (stackKind n (.var rfl)) (.var rfl)))
  let ctx := common n :: D :: g
  have nk : HasType [] (method snd n :: ctx) (.var 1) (common n) := .var rfl (commonKind n)
  have np : HasType [] ctx (.var 0) (common n) := .var rfl (commonKind n)
  have push := HasType.app (castLeft nk) (kType (d := []) (g := method snd n :: ctx))
  have peel := HasType.app (castRight np) (pType (i := 1) (g := ctx) (d := []) rfl)
  exact .lam (by kinds) (.app (.lam (commonKind n) (.app (.lam km push) peel)) input)

theorem twoUses (n : Nat) : HasType [] [] (Q089Rechoose.use (numeral n)) (.arr D (method fst n)) :=
  useAt n (numeralCommon n)

/-- The term whose every positive certificate has a guarded mixed cycle still
    has a target derivation with the exact same variables, lambdas and applications. -/
theorem control : Typable Q089Rechoose.subject := ⟨[],[],_,by simp,twoUses 2⟩

/-- For each count at least two, the original subject has both published
    typings, yet every positive certificate for it has a guarded mixed cycle. -/
theorem wholeFamily (n : Nat) :
    let m := Q089Rechoose.use (numeral (n+2))
    Positive.Typable m ∧ Typable m ∧
      ∀ {g c a}, Q016Identity.Typed g c a → c.erase = m →
        Q087FoldCycles.GuardedCycle (Q088MixedCycles.mixed c) := by
  intro m
  refine ⟨⟨[],_,by simp,Q089Rechoose.numeralPositive _⟩,⟨[],[],_,by simp,twoUses _⟩,?_⟩
  intro g c a h same
  exact Q089Rechoose.unavoidableDouble (iterTerm (.var 1) (.var 0) n) h same

open Q013 (renameTerm substTerm Beta)
open Q001Basis (Steps lamSteps appendSteps appSteps)
open Q020Spine (leadingLambdas)

private def extendTower : Nat → Term → Term
  | 0, t => t
  | n+1, t => .lam (renameTerm Nat.succ (extendTower n t))

private theorem leadingRename (m : Term) (r : Nat → Nat) :
    leadingLambdas (renameTerm r m) = leadingLambdas m := by
  induction m generalizing r with
  | var | app => rfl
  | lam _ ih => simp only [renameTerm,leadingLambdas,ih]

private theorem towerLength (n : Nat) (t : Term) :
    leadingLambdas (extendTower n t) = leadingLambdas t + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [extendTower,leadingLambdas,leadingRename,ih]; omega

private theorem unrollK (n : Nat) (z : Term) :
    Steps (iterTerm Term.kestrel z n) (extendTower n z) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply appendSteps (appSteps (f := Term.kestrel) .refl ih)
    exact .next (Beta.root (b := .lam (.var 1))) .refl

private theorem iterSub (s : Nat → Term) (f z : Term) (n : Nat) :
    substTerm s (iterTerm f z n) = iterTerm (substTerm s f) (substTerm s z) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [iterTerm,substTerm,ih]

private theorem exposed (n : Nat) :
    Steps (Q089Rechoose.use (numeral n)) (.lam (.lam (extendTower n (.var 0)))) := by
  apply Steps.next (.lam (.left (.lam Beta.root)))
  apply Steps.next (.lam Beta.root)
  apply Steps.next (.lam Beta.root)
  simp only [substTerm,iterSub]
  exact lamSteps (lamSteps (unrollK n (.var 0)))

/-- No fixed proper result type works for unboundedly many of the original
    terms, even with varied well-formed term contexts and arbitrary finite kinds. -/
theorem boundedAtType (proper : HasKind d t .star) : ∃ bound, ∀ n {g}, Q015Reduction.Good d g →
    HasType d g (Q089Rechoose.use (numeral n)) t → n+2 ≤ bound := by
  obtain ⟨b,lim⟩ := Q023Normalization.uniformLeadingLambdaBound proper
  refine ⟨b,?_⟩
  intro n g good typed
  have keep {u v} (steps : Steps u v) (h : HasType d g u t) : HasType d g v t := by
    induction steps with
    | refl => exact h
    | next step _ ih => exact ih (Q015Reduction.subjectReduction h good step)
  have h := lim (keep (exposed n) typed)
  simpa [leadingLambdas,towerLength] using h

end Problem5.Work.Q089Numeral
