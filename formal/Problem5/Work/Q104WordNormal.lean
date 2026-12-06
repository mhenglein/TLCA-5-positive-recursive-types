import Problem5.Work.Q055PushPeel

namespace Problem5.Work.Q104WordNormal

open Problem5
open Q013 (Beta renameTerm substTerm)
open Q001Basis (Steps InScope)
open Q014Translation (SimpleTy)
open Q031FixedObserver (SimplyTyped)
open Q055PushPeel (D endo o peel supplied wordTy)

/-- Left-associated application of a term to the ambient argument. -/
def applyMany (f a : Term) : Nat → Term
  | 0 => f
  | n + 1 => .app (applyMany f a n) a

/-- A finite number of leading lambdas around an open word. The recursive
    formulation makes the next beta step expose the previous action directly. -/
def nest : Nat → Term → Term
  | 0, m => m
  | n + 1, m => .lam (renameTerm Nat.succ (nest n m))

/-- The canonical open action `lambda^v.(z a^u)`. -/
def action (a z : Term) (u v : Nat) : Term := nest v (applyMany z a u)

/-- A fixed fresh seed is carried through every ground observation. At an
    arrow, an argument is related when it has some action shape, and the
    application is required to have the same shape with the same seed. -/
def Related (a x : Term) : SimpleTy → Term → Prop
  | .atom _, m => ∃ u v, Steps m (action a x u v)
  | .arr p q, m => ∀ n, Related a x p n → Related a x q (.app m n)

private def liftTerms (ρ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i + 1 => renameTerm Nat.succ (ρ i)

private theorem substRename (s : Nat → Term) (r : Nat → Nat) (m : Term) :
    substTerm s (renameTerm r m) = substTerm (fun i => s (r i)) m := by
  induction m generalizing s r with
  | var => rfl
  | app f u ihf ihu => simp [renameTerm, substTerm, ihf, ihu]
  | lam b ih =>
    simp only [renameTerm, substTerm, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> rfl

private theorem renameRename (m : Term) (r s : Nat → Nat) :
    renameTerm s (renameTerm r m) = renameTerm (fun i => s (r i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app f u ihf ihu => simp [renameTerm, ihf, ihu]
  | lam b ih =>
    simp only [renameTerm, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> rfl

private theorem renameSubst (r : Nat → Nat) (s : Nat → Term) (m : Term) :
    renameTerm r (substTerm s m) =
      substTerm (fun i => renameTerm r (s i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app f u ihf ihu => simp [renameTerm, substTerm, ihf, ihu]
  | lam b ih =>
    simp only [renameTerm, substTerm, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change renameTerm (upRen r) (renameTerm Nat.succ (s i)) =
        renameTerm Nat.succ (renameTerm r (s i))
      calc
        renameTerm (upRen r) (renameTerm Nat.succ (s i)) =
            renameTerm (fun j => upRen r (Nat.succ j)) (s i) := by
              exact renameRename (s i) Nat.succ (upRen r)
        _ = renameTerm (fun j => Nat.succ (r j)) (s i) := by
              have eq : (fun j => upRen r (Nat.succ j)) =
                  (fun j => Nat.succ (r j)) := by
                rfl
              exact congrArg (fun q => renameTerm q (s i)) eq
        _ = renameTerm Nat.succ (renameTerm r (s i)) := by
              symm
              exact renameRename (s i) r Nat.succ

private theorem renameId (m : Term) : renameTerm id m = m := by
  induction m with
  | var => rfl
  | app f u ihf ihu => simp [renameTerm, ihf, ihu]
  | lam b ih =>
    have eq : upRen id = id := by funext i; cases i <;> rfl
    simp [renameTerm, eq, ih]

private theorem substVar (m : Term) (r : Nat → Nat) :
    substTerm (fun i => .var (r i)) m = renameTerm r m := by
  induction m generalizing r with
  | var => rfl
  | app f u ihf ihu => simp [renameTerm, substTerm, ihf, ihu]
  | lam b ih =>
    change Term.lam (substTerm _ b) = .lam (renameTerm (upRen r) b)
    rw [← ih]
    apply congrArg (fun s => Term.lam (substTerm s b))
    funext i
    cases i <;> rfl

private theorem substId (m : Term) : substTerm (fun i => .var i) m = m := by
  have h := substVar m (fun i => i)
  simpa only [id] using h.trans (renameId m)

private theorem liftCompose (s t : Nat → Term) (i : Nat) :
    substTerm (liftTerms s) (liftTerms t i) =
      liftTerms (fun j => substTerm s (t j)) i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftTerms]
    rw [substRename, renameSubst]
    apply congrArg (fun q => substTerm q (t i))
    funext j
    simp [liftTerms]

private theorem substCompose (s t : Nat → Term) (m : Term) :
    substTerm s (substTerm t m) =
      substTerm (fun i => substTerm s (t i)) m := by
  induction m generalizing s t with
  | var => rfl
  | app f u ihf ihu => simp [substTerm, ihf, ihu]
  | lam b ih =>
    simp only [substTerm, Term.lam.injEq]
    rw [ih]
    congr 1
    funext i
    exact liftCompose s t i

private theorem substBetaLift (ρ : Nat → Term) (arg : Term) (m : Term) :
    substTerm (fun | 0 => arg | i + 1 => .var i)
        (substTerm (liftTerms ρ) m) =
      substTerm (fun | 0 => arg | i + 1 => ρ i) m := by
  rw [substCompose]
  apply congrArg (fun s => substTerm s m)
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftTerms]
    rw [substRename]
    have eq :
        (fun j => (fun | 0 => arg | k + 1 => .var k) (Nat.succ j)) =
          (fun j => .var j) := by
      funext j
      rfl
    rw [eq, substId]

/-- Renaming preserves one beta step. -/
private theorem renameBeta (r : Nat → Nat) {m n : Term} (red : Beta m n) :
    Beta (renameTerm r m) (renameTerm r n) := by
  cases red with
  | root =>
    rename_i b a
    rw [renameSubst]
    change Beta (.app (.lam (renameTerm (upRen r) b)) (renameTerm r a))
      (substTerm (fun i => renameTerm r
        ((fun | 0 => a | i + 1 => .var i) i)) b)
    have eq :
        substTerm (fun | 0 => renameTerm r a | i + 1 => .var i)
            (renameTerm (upRen r) b) =
          substTerm (fun i => renameTerm r
            ((fun | 0 => a | i + 1 => .var i) i)) b := by
      rw [substRename]
      apply congrArg (fun q => substTerm q b)
      funext i
      cases i <;> simp [upRen, renameTerm]
    exact eq ▸ Beta.root
  | lam red => exact Beta.lam (renameBeta (upRen r) red)
  | left red => exact Beta.left (renameBeta r red)
  | right red => exact Beta.right (renameBeta r red)

private theorem renameSteps (r : Nat → Nat) {m n : Term} :
    Steps m n → Steps (renameTerm r m) (renameTerm r n)
  | .refl => .refl
  | .next red rest => .next (renameBeta r red) (renameSteps r rest)

/-- One-step reduction on an open term can be transported backwards through
    the logical relation. -/
theorem relatedBackward {a x : Term} {ty : SimpleTy} {m n : Term}
    (red : Beta m n) : Related a x ty n → Related a x ty m := by
  induction ty generalizing m n with
  | atom =>
    intro h
    obtain ⟨u, v, steps⟩ := h
    exact ⟨u, v, .next red steps⟩
  | arr p q ihp ihq =>
    intro h r hr
    exact ihq (Beta.left (a := r) red) (h r hr)

theorem relatedSteps {a x : Term} {ty : SimpleTy} {m n : Term}
    (steps : Steps m n) : Related a x ty n → Related a x ty m := by
  induction steps with
  | refl => intro h; exact h
  | next red _ ih => intro h; exact relatedBackward red (ih h)

private theorem kestrelStep (r : Term) :
    Steps (.app Term.kestrel r) (.lam (renameTerm Nat.succ r)) := by
  apply Steps.next Beta.root
  exact .refl

private theorem relatedK (a x : Term) : Related a x endo Term.kestrel := by
  intro r hr
  obtain ⟨u, v, steps⟩ := hr
  refine ⟨u, v + 1, ?_⟩
  exact Q001Basis.appendSteps (kestrelStep r)
    (Q001Basis.lamSteps (renameSteps Nat.succ steps))

/-- The ambient form of `lambda r.r a`, where `a` may have free variables. -/
def peelAt (a : Term) : Term :=
  .lam (.app (.var 0) (renameTerm Nat.succ a))

private theorem peelStep (a r : Term) :
    Beta (.app (peelAt a) r) (.app r a) := by
  unfold peelAt
  change Beta (.app (.lam _) r) _
  have root : Beta
      (.app (.lam (.app (.var 0) (renameTerm Nat.succ a))) r)
      (substTerm (fun | 0 => r | i + 1 => .var i)
        (.app (.var 0) (renameTerm Nat.succ a))) := Beta.root
  simpa only [substTerm, renameTerm, substRename, substId] using root

private theorem actionZeroApp (a x : Term) (u : Nat) :
    Steps (.app (action a x u 0) a) (action a x (u + 1) 0) := by
  change Steps (.app (applyMany x a u) a) (applyMany x a (u + 1))
  exact .refl

private theorem actionSuccApp (a x : Term) (u v : Nat) :
    Beta (.app (action a x u (v + 1)) a) (action a x u v) := by
  change Beta (.app (.lam (renameTerm Nat.succ (nest v (applyMany x a u)))) a)
    (nest v (applyMany x a u))
  have root : Beta
      (.app (.lam (renameTerm Nat.succ (nest v (applyMany x a u)))) a)
      (substTerm (fun | 0 => a | i + 1 => .var i)
        (renameTerm Nat.succ (nest v (applyMany x a u)))) := Beta.root
  rw [substRename] at root
  have eq :
      (fun i => (fun | 0 => a | j + 1 => .var j) (Nat.succ i)) =
        (fun i => .var i) := by
    funext i
    rfl
  rw [eq, substId] at root
  exact root

private theorem relatedPeel (a x : Term) : Related a x endo (peelAt a) := by
  intro r hr
  obtain ⟨u, v, steps⟩ := hr
  apply relatedBackward (peelStep a r)
  cases v with
  | zero =>
    refine ⟨u + 1, 0, ?_⟩
    exact Q001Basis.appendSteps (Q001Basis.leftSteps steps) (actionZeroApp a x u)
  | succ v =>
    refine ⟨u, v, ?_⟩
    exact Q001Basis.appendSteps (Q001Basis.leftSteps steps)
      (.next (actionSuccApp a x u v) .refl)

def EnvRelated (a x : Term) (g : List SimpleTy) (ρ : Nat → Term) : Prop :=
  ∀ i t, g[i]? = some t → Related a x t (ρ i)

private theorem envLift (h : EnvRelated a x g ρ) (arg : Term)
    (ha : Related a x t arg) :
    EnvRelated a x (t :: g) (fun | 0 => arg | i + 1 => ρ i) := by
  intro i u entry
  cases i with
  | zero =>
      have eq : t = u := by simpa using entry
      subst u
      exact ha
  | succ i => exact h i u (by simpa using entry)

theorem fundamental {g : List SimpleTy} {m : Term} {ty : SimpleTy}
    (typed : SimplyTyped g m ty) (env : EnvRelated a x g ρ) :
    Related a x ty (substTerm ρ m) := by
  induction typed generalizing ρ with
  | var entry => exact env _ _ entry
  | @lam g a m b body ih =>
    intro arg ha
    have bodyRel := ih (ρ := fun | 0 => arg | i + 1 => ρ i)
      (envLift env arg ha)
    have red : Beta
        (.app (substTerm ρ (.lam m)) arg)
        (substTerm (fun | 0 => arg | i + 1 => ρ i) m) := by
      change Beta
        (.app (.lam (substTerm (liftTerms ρ) m)) arg)
        (substTerm (fun | 0 => arg | i + 1 => ρ i) m)
      rw [← substBetaLift]
      exact Beta.root
    exact relatedBackward red bodyRel
  | app fn arg ihfn iharg =>
    exact (ihfn env) _ (iharg env)

private theorem wordRelated (typed : SimplyTyped [] w wordTy) (a x : Term) :
    Related a x wordTy w := by
  have h := fundamental (a := a) (x := x) (ρ := fun i => .var i) typed (by
    intro i t entry
    simp at entry)
  rw [substId] at h
  exact h

private theorem simpleScope {g : List SimpleTy} {m : Term} {ty : SimpleTy}
    (typed : SimplyTyped g m ty) : InScope g.length m := by
  induction typed with
  | var entry => exact List.getElem?_eq_some_iff.mp entry |>.choose
  | lam body ih => exact ih
  | app fn arg ihfn iharg => exact ⟨ihfn, iharg⟩

private theorem substScoped (m : Term) (sc : InScope n m)
    (agree : ∀ i, i < n → s i = .var i) : substTerm s m = m := by
  induction m generalizing n s with
  | var i => exact agree i sc
  | app f u ihf ihu => simp only [substTerm, ihf sc.1 agree, ihu sc.2 agree]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih sc
    intro i lt
    cases i with
    | zero => rfl
    | succ i => simp [agree i (Nat.lt_of_succ_lt_succ lt), renameTerm]

private theorem suppliedExpand {w : Term} (typed : SimplyTyped [] w wordTy) (a x : Term) :
    Steps (.app (.app (supplied w) a) x)
      (.app (.app (.app w Term.kestrel) (peelAt a)) x) := by
  apply Steps.next (Beta.left (Beta.root (a := a)))
  change Steps
    (.app (substTerm (fun | 0 => a | i + 1 => .var i)
      (.app (.app w Term.kestrel) peel)) x)
    (.app (.app (.app w Term.kestrel) (peelAt a)) x)
  have hwScope : InScope 0 w := simpleScope typed
  have hw := substScoped (s := fun | 0 => a | i + 1 => .var i) w hwScope (by
    intro i hi
    exact False.elim (Nat.not_lt_zero _ hi))
  have hk : InScope 0 Term.kestrel := by simp [Term.kestrel, InScope]
  have hk' := substScoped (s := fun | 0 => a | i + 1 => .var i)
    Term.kestrel hk (by intro i hi; exact False.elim (Nat.not_lt_zero _ hi))
  have hp : substTerm (fun | 0 => a | i + 1 => .var i) peel = peelAt a := by
    simp only [Q055PushPeel.peel, peelAt, substTerm]
  have hbody : substTerm (fun | 0 => a | i + 1 => .var i)
      (.app (.app w Term.kestrel) peel) =
      .app (.app w Term.kestrel) (peelAt a) := by
    simp only [substTerm]
    rw [hw, hk', hp]
  rw [hbody]
  exact .refl

/-- The first operational obligation for Q104. -/
theorem wordNormal (typed : SimplyTyped [] w wordTy) (a x : Term) :
    ∃ u v, Steps
      (.app (.app (supplied w) a) x)
      (nest v (applyMany x a u)) := by
  have rel := wordRelated typed a x
  have result := rel Term.kestrel (relatedK a x) (peelAt a) (relatedPeel a x)
    x ⟨0, 0, .refl⟩
  obtain ⟨u, v, steps⟩ := result
  exact ⟨u, v, Q001Basis.appendSteps (suppliedExpand typed a x) steps⟩

private theorem substituteBeta (step : Beta m n) (σ : Nat → Term) :
    Beta (substTerm σ m) (substTerm σ n) := by
  induction step generalizing σ with
  | @root b a =>
    change Beta (.app (.lam (substTerm (liftTerms σ) b)) (substTerm σ a)) _
    have eq : substTerm σ (substTerm (fun | 0 => a | i+1 => .var i) b) =
        substTerm (fun | 0 => substTerm σ a | i+1 => σ i) b := by
      rw [substCompose]
      congr 1
      funext i
      cases i <;> rfl
    have one := Beta.root (a := substTerm σ a) (b := substTerm (liftTerms σ) b)
    exact Eq.mp (congrArg (Beta (.app (.lam (substTerm (liftTerms σ) b)) (substTerm σ a)))
      ((substBetaLift σ (substTerm σ a) b).trans eq.symm)) one
  | lam _ ih => exact .lam (ih (liftTerms σ))
  | left _ ih => exact .left (ih σ)
  | right _ ih => exact .right (ih σ)

private theorem substituteSteps (path : Steps m n) (σ : Nat → Term) :
    Steps (substTerm σ m) (substTerm σ n) := by
  induction path with
  | refl => exact .refl
  | next one _ ih => exact .next (substituteBeta one σ) ih

private theorem subMany (σ : Nat → Term) (m a : Term) (n : Nat) :
    substTerm σ (applyMany m a n) = applyMany (substTerm σ m) (substTerm σ a) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun z => Term.app z (substTerm σ a)) ih

private theorem subNest (σ : Nat → Term) (v : Nat) (m : Term) :
    substTerm σ (nest v m) = nest v (substTerm σ m) := by
  induction v with
  | zero => rfl
  | succ _ ih =>
    change Term.lam (substTerm (liftTerms σ) (renameTerm Nat.succ _)) = .lam (renameTerm Nat.succ _)
    rw [← ih,substRename,renameSubst]
    rfl

/-- One pair of counts, chosen using two rigid variables, works for every
    actual pair of arguments, including open terms and arbitrary redexes. -/
theorem uniformAction (typed : SimplyTyped [] w wordTy) :
    ∃ u v, ∀ a x, Steps (.app (.app (supplied w) a) x) (action a x u v) := by
  obtain ⟨u,v,path⟩ := wordNormal typed (.var 1) (.var 0)
  refine ⟨u,v,?_⟩
  intro a x
  let σ : Nat → Term
    | 0 => x
    | 1 => a
    | i+2 => .var i
  have sc : InScope 0 (supplied w) := Q001Basis.scopeOfPositive (Q055PushPeel.positive typed)
  have same : substTerm σ (supplied w) = supplied w :=
    substScoped _ sc (fun i hi => (Nat.not_lt_zero i hi).elim)
  have sub := substituteSteps path σ
  simpa only [action,substTerm,same,subNest,subMany,σ] using sub

def Wzero : Term := .lam (.lam (.lam (.var 0)))

def Werase : Term :=
  .lam (.lam (.lam
    (.app (.lam (.var 1))
      (.app (.var 2) (.app (.var 1) (.var 0))))))

/-- Two ordinary controls. They are deliberately kept as separate conjunctions
    so agents can reuse either typing witness without importing the other. -/
theorem controlZero : SimplyTyped [] Wzero wordTy ∧
    ∀ a x, ∃ u v, Steps
      (.app (.app (supplied Wzero) a) x)
      (nest v (applyMany x a u)) := by
  constructor
  · apply SimplyTyped.lam
    apply SimplyTyped.lam
    apply SimplyTyped.lam
    exact .var rfl
  · intro a x
    exact wordNormal (w := Wzero) (by
      apply SimplyTyped.lam
      apply SimplyTyped.lam
      apply SimplyTyped.lam
      exact .var rfl) a x

theorem controlErase : SimplyTyped [] Werase wordTy ∧
    ∀ a x, ∃ u v, Steps
      (.app (.app (supplied Werase) a) x)
      (nest v (applyMany x a u)) := by
  constructor
  · apply SimplyTyped.lam
    apply SimplyTyped.lam
    apply SimplyTyped.lam
    apply SimplyTyped.app
    · apply SimplyTyped.lam
      exact .var rfl
    · apply SimplyTyped.app
      · exact .var rfl
      · apply SimplyTyped.app
        · exact .var rfl
        · exact .var rfl
  · intro a x
    exact wordNormal (w := Werase) (by
      apply SimplyTyped.lam
      apply SimplyTyped.lam
      apply SimplyTyped.lam
      apply SimplyTyped.app
      · apply SimplyTyped.lam
        exact .var rfl
      · apply SimplyTyped.app
        · exact .var rfl
        · apply SimplyTyped.app
          · exact .var rfl
          · exact .var rfl) a x

end Problem5.Work.Q104WordNormal
