import Problem5.Work.Q117RebindingOmega

namespace Problem5.Work.Q119Iteration
open Omega Q001Basis
open Q117RebindingOmega (base gTy constructorKind)

inductive Form where
  | outerCall
  | outerLambda
  | outerDouble
  deriving DecidableEq, Repr

/-- The three callbacks put one unused lambda at different points in the calls. -/
def callback : Form → Term
  | .outerCall => .lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.var 1)))))
  | .outerLambda => .lam (.lam (.lam (.app (.var 2) (.app (.var 2) (.var 1)))))
  | .outerDouble => .lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.app (.var 2) (.var 1))))))

private def resultBody (form : Form) (t x : Ty) : Ty :=
  match form with
  | .outerCall => .app t (.arr base (.app t x))
  | .outerLambda => .arr base (.app t (.app t x))
  | .outerDouble => .app t (.arr base (.app t (.app t x)))

private def result (form : Form) (t : Ty) : Ty :=
  .all .star (.arr (.var 0) (resultBody form (t.rename Nat.succ) (.var 0)))

def scheme (form : Form) : Ty :=
  .all constructorKind (.arr (gTy (.var 0)) (result form (.var 0)))

private theorem shift (h : HasKind d t k) : HasKind (j :: d) (t.rename Nat.succ) k :=
  kindRen h (fun _ _ eq => eq)

private theorem baseKind : HasKind d base .star := .all (.var rfl)

private theorem gKind (h : HasKind d t constructorKind) : HasKind d (gTy t) .star :=
  .all (.arr (.var rfl) (.app (shift h) (.var rfl)))

private theorem schemeKind (form : Form) : HasKind d (scheme form) .star := by
  have kt : HasKind (.star :: constructorKind :: d) (.var 1) constructorKind := .var rfl
  have kx : HasKind (.star :: constructorKind :: d) (.var 0) .star := .var rfl
  apply HasKind.all
  apply HasKind.arr (gKind (.var rfl))
  apply HasKind.all
  apply HasKind.arr kx
  cases form with
  | outerCall => exact .app kt (.arr baseKind (.app kt kx))
  | outerLambda => exact .arr baseKind (.app kt (.app kt kx))
  | outerDouble => exact .app kt (.arr baseKind (.app kt (.app kt kx)))

/-- Each callback accepts a generic function sending X to T X. -/
theorem callbackScheme (form : Form) : HasType d g (callback form) (scheme form) := by
  have kt : HasKind (.star :: constructorKind :: d) (.var 1) constructorKind := .var rfl
  have kx : HasKind (.star :: constructorKind :: d) (.var 0) .star := .var rfl
  let old := (gTy (.var 0) :: g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)
  let gy := .var 0 :: old
  let gz := base :: gy
  have ky : HasType (.star :: constructorKind :: d) gz (.var 1) (.var 0) :=
    .var rfl kx
  have gInside : HasType (.star :: constructorKind :: d) gz (.var 2) (gTy (.var 1)) :=
    .var rfl (gKind kt)
  have gOutside : HasType (.star :: constructorKind :: d) gy (.var 1) (gTy (.var 1)) :=
    .var rfl (gKind kt)
  have inner : HasType (.star :: constructorKind :: d) gz (.app (.var 2) (.var 1))
      (.app (.var 1) (.var 0)) := .app (gInside.inst kx) ky
  cases form <;> apply HasType.gen <;> apply HasType.lam (gKind (.var rfl)) <;>
    apply HasType.gen <;> apply HasType.lam kx
  · exact .app (gOutside.inst (.arr baseKind (.app kt kx))) (.lam baseKind inner)
  · exact .lam baseKind (.app (gInside.inst (.app kt kx)) inner)
  · exact .app (gOutside.inst (.arr baseKind (.app kt (.app kt kx))))
      (.lam baseKind (.app (gInside.inst (.app kt kx)) inner))

private def pad : Nat → Ty → Ty
  | 0, x => x
  | n+1, x => .arr base (pad n x)

private def constructor (n : Nat) : Ty := .abs .star (pad n (.var 0))

/-- At level n, the result has n unused inputs before returning X. -/
def input (n : Nat) : Ty := .all .star (.arr (.var 0) (pad n (.var 0)))

private theorem padRename (n : Nat) (x : Ty) (r : Nat → Nat) :
    (pad n x).rename r = pad n (x.rename r) := by
  induction n <;> simp [pad, Ty.rename, *] <;> rfl

private theorem padSubst (n : Nat) (x : Ty) (s : Nat → Ty) :
    (pad n x).subst s = pad n (x.subst s) := by
  induction n <;> simp [pad, Ty.subst, *] <;> rfl

private theorem closedConstructor (n : Nat) (r : Nat → Nat) :
    (constructor n).rename r = constructor n := by
  simp [constructor, Ty.rename, padRename, upRen]

private theorem padKind (n : Nat) (h : HasKind d x .star) : HasKind d (pad n x) .star := by
  induction n with
  | zero => exact h
  | succ n ih => exact .arr baseKind ih

private theorem ctorKind (n : Nat) : HasKind d (constructor n) constructorKind :=
  .abs (padKind n (.var rfl))

private theorem inputKind (n : Nat) : HasKind d (input n) .star :=
  .all (.arr (.var rfl) (padKind n (.var rfl)))

private theorem applyConstructor (n : Nat) (x : Ty) : Conv (.app (constructor n) x) (pad n x) := by
  have beta : Conv (.app (constructor n) x) (instantiate (pad n (.var 0)) x) := .beta
  simpa [instantiate, padSubst, Ty.subst] using beta

private theorem padConv (n : Nat) (h : Conv x y) : Conv (pad n x) (pad n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .arr .refl ih

private theorem padAdd (n k : Nat) (x : Ty) : pad n (pad k x) = pad (k+n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    exact congrArg (Ty.arr base) ih

private theorem inputConv (n : Nat) : Conv (gTy (constructor n)) (input n) := by
  unfold gTy input
  rw [closedConstructor]
  exact .all (.arr .refl (applyConstructor n _))

def nextLevel (form : Form) (n : Nat) : Nat :=
  match form with
  | .outerCall | .outerLambda => n+n+1
  | .outerDouble => n+n+n+1

private theorem resultConv (form : Form) (n : Nat) :
    Conv (result form (constructor n)) (input (nextLevel form n)) := by
  unfold result input
  rw [closedConstructor]
  apply Conv.all
  apply Conv.arr .refl
  cases form with
  | outerCall =>
    have h := (applyConstructor n (.arr base (.app (constructor n) (.var 0)))).trans
      (padConv n (Conv.arr .refl (applyConstructor n (.var 0))))
    change Conv _ (pad (n+n+1) (.var 0))
    change Conv _ (pad n (pad (n+1) (.var 0))) at h
    rw [padAdd, show n+1+n = n+n+1 by omega] at h
    exact h
  | outerLambda =>
    have h := (applyConstructor n (.app (constructor n) (.var 0))).trans
      (padConv n (applyConstructor n (.var 0)))
    exact .arr .refl (by simpa only [padAdd] using h)
  | outerDouble =>
    have inner := (applyConstructor n (.app (constructor n) (.var 0))).trans
      (padConv n (applyConstructor n (.var 0)))
    rw [padAdd] at inner
    have outer := (applyConstructor n (.arr base (.app (constructor n) (.app (constructor n) (.var 0))))).trans
      (padConv n (Conv.arr .refl inner))
    change Conv _ (pad n (pad (n+n+1) (.var 0))) at outer
    rw [padAdd, show n+n+1+n = n+n+n+1 by omega] at outer
    exact outer

private theorem once (form : Form) (hf : HasType d g f (scheme form))
    (hu : HasType d g u (input n)) : HasType d g (.app f u) (input (nextLevel form n)) := by
  have instanceAt : HasType d g f (.arr (gTy (constructor n)) (result form (constructor n))) := by
    cases form <;> exact hf.inst (ctorKind n)
  exact .conv (.app instanceAt (.conv hu (.sym (inputConv n)) (gKind (ctorKind n))))
    (resultConv form n) (inputKind _)

/-- Apply the same raw function n times; no term reduction is used. -/
def calls (f u : Term) : Nat → Term
  | 0 => u
  | n+1 => .app f (calls f u n)

def level (form : Form) (k : Nat) : Nat → Nat
  | 0 => k
  | n+1 => nextLevel form (level form k n)

/-- The same function may be specialized again after every call. -/
theorem iterateTyping (form : Form) (hf : HasType d g f (scheme form))
    (hu : HasType d g u (input k)) (n : Nat) :
    HasType d g (calls f u n) (input (level form k n)) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact once form hf ih

private theorem identityAt : HasType d g Term.identity (input 0) :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- Bind the callback once, then call it repeatedly on the identity. -/
theorem sharedIdentity (form : Form) (n : Nat) :
    Omega.Typable (.app (.lam (calls (.var 0) Term.identity n)) (callback form)) := by
  refine ⟨[], [], input (level form 0 n), by simp, .app (.lam (schemeKind form) ?_) (callbackScheme form)⟩
  exact iterateTyping form (.var rfl (schemeKind form)) identityAt n

/-- The starting value may be supplied after the callback. -/
theorem sharedParameter (form : Form) (n : Nat) :
    Omega.Typable (.app (.lam (.lam (calls (.var 1) (.var 0) n))) (callback form)) := by
  refine ⟨[], [], .arr (input 0) (input (level form 0 n)), by simp,
    .app (.lam (schemeKind form) (.lam (inputKind 0) ?_)) (callbackScheme form)⟩
  exact iterateTyping form (.var rfl (schemeKind form)) (.var rfl (inputKind 0)) n

/-- The starting value may also be supplied before the callback. -/
theorem externalParameter (form : Form) (n : Nat) :
    Omega.Typable (.lam (.app (.lam (calls (.var 0) (.var 1) n)) (callback form))) := by
  refine ⟨[], [], .arr (input 0) (input (level form 0 n)), by simp,
    .lam (inputKind 0) (.app (.lam (schemeKind form) ?_) (callbackScheme form))⟩
  exact iterateTyping form (.var rfl (schemeKind form)) (.var rfl (inputKind 0)) n


/-- Types used in the finite client derivations. -/
private inductive Annotation where
  | level (n : Nat)
  | shared
  | arr (a b : Annotation)
  deriving DecidableEq

private def denote (form : Form) : Annotation → Ty
  | .level n => input n
  | .shared => scheme form
  | .arr a b => .arr (denote form a) (denote form b)

private theorem kindOf (form : Form) (a : Annotation) : HasKind [] (denote form a) .star := by
  induction a with
  | level n => exact inputKind n
  | shared => exact schemeKind form
  | arr _ _ ha hb => exact .arr ha hb

private structure Derivation (form : Form) (g : List Annotation) (a : Annotation) where
  term : Term
  proof : HasType [] (g.map (denote form)) term (denote form a)

private def bound (a : Annotation) (i : Nat) (h : g[i]? = some a := by decide) : Derivation form g a :=
  ⟨.var i, .var (by simp [h]) (kindOf form a)⟩

private def bind (a : Annotation) (body : Derivation form (a :: g) b) :
    Derivation form g (.arr a b) := ⟨.lam body.term, .lam (kindOf form a) body.proof⟩

private def applyFn (f : Derivation form g (.arr a b)) (u : Derivation form g a) :
    Derivation form g b := ⟨.app f.term u.term, .app f.proof u.proof⟩

private def invoke (f : Derivation form g .shared) (u : Derivation form g (.level k)) :
    Derivation form g (.level (nextLevel form k)) :=
  ⟨.app f.term u.term, once form f.proof u.proof⟩

private def idTerm : Derivation form g (.level 0) := ⟨Term.identity, identityAt⟩
private def literal : Derivation form g .shared := ⟨callback form, callbackScheme form⟩

private def close (form : Form) (h : Derivation form [] a) : {m : Term // Omega.Typable m} :=
  ⟨h.term, ⟨[], [], _, by simp, h.proof⟩⟩


/-- Each entry is a target derivation for the raw subject obtained by erasing the annotations. -/
private def checkedClients : List {m : Term // Omega.Typable m} := [
  close .outerCall (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))) literal),
  close .outerLambda (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))) literal),
  close .outerLambda (applyFn (bind .shared (bind (.level 0) (invoke (bound .shared 1) (invoke (bound .shared 1) (bound (.level 0) 0))))) literal),
  close .outerLambda (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (bound (.level 0) 1)))) literal)),
  close .outerCall (applyFn (bind .shared (bind (.level 0) (invoke (bound .shared 1) (invoke (bound .shared 1) idTerm)))) literal),
  close .outerLambda (applyFn (bind .shared (bind (.level 0) (invoke (bound .shared 1) (invoke (bound .shared 1) idTerm)))) literal),
  close .outerCall (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))) literal)),
  close .outerLambda (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))) literal)),
  close .outerCall (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm)))) literal),
  close .outerLambda (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm)))) literal),
  close .outerDouble (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))) literal),
  close .outerDouble (applyFn (bind .shared (bind (.level 0) (invoke (bound .shared 1) (invoke (bound .shared 1) (bound (.level 0) 0))))) literal),
  close .outerLambda (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) (bound (.level 0) 1))))) literal)),
  close .outerLambda (bind (.arr .shared (.level 0)) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (applyFn (bound (.arr .shared (.level 0)) 1) (bound .shared 0))))) literal)),
  close .outerDouble (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (bound (.level 0) 1)))) literal)),
  close .outerCall (applyFn (bind .shared (bind (.arr (.level 3) (.level 0)) (applyFn (bound (.arr (.level 3) (.level 0)) 0) (invoke (bound .shared 1) (invoke (bound .shared 1) idTerm))))) literal),
  close .outerLambda (applyFn (bind .shared (bind (.arr (.level 3) (.level 0)) (applyFn (bound (.arr (.level 3) (.level 0)) 0) (invoke (bound .shared 1) (invoke (bound .shared 1) idTerm))))) literal),
  close .outerDouble (applyFn (bind .shared (bind (.level 0) (invoke (bound .shared 1) (invoke (bound .shared 1) idTerm)))) literal),
  close .outerCall (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm)))) literal)),
  close .outerLambda (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm)))) literal)),
  close .outerLambda (bind (.arr (.level 0) (.level 0)) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (applyFn (bound (.arr (.level 0) (.level 0)) 1) idTerm)))) literal)),
  close .outerDouble (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))) literal)),
  close .outerCall (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))))) literal),
  close .outerLambda (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))))) literal),
  close .outerDouble (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm)))) literal),
  close .outerDouble (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) (bound (.level 0) 1))))) literal)),
  close .outerDouble (bind (.arr .shared (.level 0)) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (applyFn (bound (.arr .shared (.level 0)) 1) (bound .shared 0))))) literal)),
  close .outerDouble (applyFn (bind .shared (bind (.arr (.level 4) (.level 0)) (applyFn (bound (.arr (.level 4) (.level 0)) 0) (invoke (bound .shared 1) (invoke (bound .shared 1) idTerm))))) literal),
  close .outerDouble (bind (.level 0) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm)))) literal)),
  close .outerCall (bind (.arr (.level 1) (.level 0)) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (applyFn (bound (.arr (.level 1) (.level 0)) 1) (invoke (bound .shared 0) idTerm))))) literal)),
  close .outerLambda (bind (.arr (.level 1) (.level 0)) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (applyFn (bound (.arr (.level 1) (.level 0)) 1) (invoke (bound .shared 0) idTerm))))) literal)),
  close .outerDouble (bind (.arr (.level 0) (.level 0)) (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (applyFn (bound (.arr (.level 0) (.level 0)) 1) idTerm)))) literal)),
  close .outerCall (bind (.arr (.level 1) (.level 1)) (applyFn (bind .shared (invoke (bound .shared 0) (applyFn (bound (.arr (.level 1) (.level 1)) 1) (applyFn (bound (.arr (.level 1) (.level 1)) 1) (invoke (bound .shared 0) idTerm))))) literal)),
  close .outerDouble (applyFn (bind .shared (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) (invoke (bound .shared 0) idTerm))))) literal)
]

def mixedRows : List Nat := [46, 47, 51, 67, 121, 122, 135, 136, 183, 184, 185, 188, 194, 198, 199, 231, 232, 234, 239, 240, 243, 244, 287, 288, 289, 292, 293, 308, 311, 312, 313, 314, 316, 332]

def mixedTerms : List Term := checkedClients.map Subtype.val

theorem mixedTypable (h : m ∈ mixedTerms) : Omega.Typable m := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact c.property

end Problem5.Work.Q119Iteration
