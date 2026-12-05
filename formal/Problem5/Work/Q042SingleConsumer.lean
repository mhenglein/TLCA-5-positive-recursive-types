import Problem5.Work.Q038SourceSemantics
import Problem5.Work.Q012RoleGraph

namespace Problem5.Work.Q042SingleConsumer

open Q038SourceSemantics

/-- One semantic value for the function of every application. Lambdas keep independent labels. -/
inductive Uses (F : Value) : List Value → Term → Value → Prop where
  | var : g[i]? = some a → Uses F g (.var i) a
  | lam : Uses F (a :: g) m b → Uses F g (.lam m) (arrow a b)
  | app : F = arrow a b → Uses F g f F → Uses F g u a → Uses F g (.app f u) b

/-- In the path model every value has canonical input and output projections. -/
theorem split (F : Value) : ∃ D C, F = arrow D C := by
  classical
  refine ⟨fun p => ¬ F (push p false), fun p => F (push p true), ?_⟩
  funext p
  have recon : push (fun i => p (i+1)) (p 0) = p := by
    funext i; cases i <;> rfl
  cases bit : p 0 <;> simp [arrow,bit,bit ▸ recon]

open Omega

def spine : Nat → Ty
  | 0 => .all .star (.var 0)
  | n+1 => .all .star (.arr (.var 0) (spine n))

private theorem spineKind (n : Nat) : HasKind d (spine n) .star := by
  induction n generalizing d with
  | zero => exact .all (.var rfl)
  | succ n ih => exact .all (.arr (.var rfl) ih)

private theorem spineSub (n : Nat) (s : Nat → Ty) : (spine n).subst s = spine n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [spine,Ty.subst,liftSub,ih]

private theorem pop (hf : HasType d e f (spine n)) (hu : HasType d e u a) :
    HasType d e (.app f u) (spine (n-1)) := by
  cases n with
  | zero => exact .app (.inst hf (.arr (Q012.resultKind hu) (spineKind 0))) hu
  | succ n =>
    have h := HasType.inst hf (Q012.resultKind hu)
    simpa [instantiate,Ty.subst,spineSub] using h.app hu

private def Shared (F : Value) (d : List Kind) (g : List Value) (e : List Ty) :=
  ∀ (i : Nat) a, g[i]? = some a → ∃ t, e[i]? = some t ∧ HasKind d t .star ∧ (a = F → t = spine 0)

private theorem sharedCons (env : Shared F d g e) (k : HasKind d t .star) (bot : a = F → t = spine 0) :
    Shared F d (a :: g) (t :: e) := by
  intro i b loc
  cases i with
  | zero => cases loc; exact ⟨_,rfl,k,bot⟩
  | succ i => exact env i b loc

private theorem sharedLift (env : Shared F d g e) :
    Shared F (.star :: d) g (e.map (Ty.rename Nat.succ)) := by
  intro i a loc
  obtain ⟨t,atI,k,bot⟩ := env i a loc
  refine ⟨_,by simp [atI], Q001Basis.kindRen (r := Nat.succ) k (fun _ _ h => h), ?_⟩
  intro eq
  rw [bot eq]; rfl

/-- The only restriction on the target assignment is bottom for F-labelled declarations.
    Non-F variables can have any proper type in the current kind context. -/
private theorem buildSpine (eq : F = arrow D F) (h : Uses F g m a) (env : Shared F d g e) :
    ∃ t, HasType d e m t ∧ (a = F → ∃ n, t = spine n) := by
  induction h generalizing d e with
  | var loc =>
    obtain ⟨t,atI,k,bot⟩ := env _ _ loc
    exact ⟨t,.var atI k,fun yes => ⟨0,bot yes⟩⟩
  | @lam x g m y _ ih =>
    by_cases same : arrow x y = F
    · obtain ⟨dx,dy⟩ := arrowInj (same.trans eq)
      have different : x ≠ F := fun xf => noInputLoop (xf ▸ same.symm)
      have ctx := sharedCons (sharedLift env) (t := .var 0) (.var rfl) (fun bad => False.elim (different bad))
      obtain ⟨t,body,sp⟩ := ih ctx
      obtain ⟨n,rfl⟩ := sp dy
      exact ⟨spine (n+1),.gen (.lam (.var rfl) body), fun _ => ⟨_,rfl⟩⟩
    · obtain ⟨t,body,_⟩ := ih (sharedCons env (spineKind 0) (fun _ => rfl))
      exact ⟨_,.lam (spineKind 0) body, fun bad => False.elim (same bad)⟩
  | app op _ _ hf hu =>
    obtain ⟨_,fn,sp⟩ := hf env
    obtain ⟨n,rfl⟩ := sp rfl
    obtain ⟨_,arg,_⟩ := hu env
    exact ⟨_,pop fn arg,fun _ => ⟨_,rfl⟩⟩

private theorem baseEnv (g : List Value) : Shared F [] g (g.map (fun _ => spine 0)) := by
  intro i a e
  exact ⟨_,by simp [e],spineKind 0,fun _ => rfl⟩

theorem residualTypable (eq : F = arrow D F) (h : Uses F g m a) : Omega.Typable m := by
  obtain ⟨t,typed,_⟩ := buildSpine eq h (baseEnv g)
  exact ⟨[],_,t,by simp +contextual [spineKind],typed⟩

open Q012RoleGraph

private noncomputable def shape (F v : Value) : Shape := by
  classical exact if v = F then .arr .store .store else .store

private theorem finiteRoles (eq : F = arrow D C) (out : C ≠ F) (h : Uses F g m a) :
    Annotated (g.map (shape F)) m (shape F a) := by
  classical
  have inp : D ≠ F := fun same => noInputLoop (same ▸ eq)
  induction h with
  | var loc => exact .var (by simp [loc])
  | @lam x g m y _ ih =>
    by_cases same : arrow x y = F
    · obtain ⟨rfl,rfl⟩ := arrowInj (same.trans eq)
      simpa only [List.map_cons,shape,if_pos same,if_neg inp,if_neg out] using
        (Annotated.indexedLam ih)
    · simpa only [shape,if_neg same] using Annotated.storeLam ih
  | app op _ _ hf hu =>
    obtain ⟨rfl,rfl⟩ := arrowInj (op.symm.trans eq)
    simp only [shape] at hf
    simp only [shape,if_neg inp] at hu
    simpa only [shape,if_neg out] using Annotated.indexedApp hf hu

/-- All-size inclusion; even open terms may have a single consumer witness. -/
theorem singleConsumerTypable (h : Uses F g m a) : Omega.Typable m := by
  obtain ⟨D,C,eq⟩ := split F
  by_cases same : C = F
  · exact residualTypable (same ▸ eq) h
  · exact annotatedTypable (finiteRoles eq same h)

/-- Every literal application in this assignment uses the same F at its function site. -/
def Only (F : Value) : (m : Term) → (Site m → Value) → Prop
  | .var _, _ => True
  | .lam b, v => Only F b (fun q => v (.body q))
  | .app f u, v => v (.fn .result) = F ∧
      Only F f (fun q => v (.fn q)) ∧ Only F u (fun q => v (.arg q))

theorem ofSites (laws : RawLaws g m v) (only : Only F m v) : Uses F g m (v .result) := by
  induction m generalizing g with
  | var => exact .var laws
  | lam b ih =>
    obtain ⟨eq,body⟩ := laws
    rw [eq]
    exact .lam (ih body only)
  | app f u hf hu =>
    obtain ⟨eq,fn,arg⟩ := laws
    obtain ⟨same,ofn,oarg⟩ := only
    exact .app (same.symm.trans eq) (same ▸ hf fn ofn) (hu arg oarg)

theorem singleConsumerSites (laws : RawLaws g m v) (only : Only F m v) : Omega.Typable m :=
  singleConsumerTypable (ofSites laws only)

/-- Every argument is a variable or lambda in the residual case. The statement
    includes all applications below binders and in both children. -/
def ValueForm : Term → Prop
  | .app _ _ => False
  | _ => True

def ValueArgs : Term → Prop
  | .var _ => True
  | .lam b => ValueArgs b
  | .app f u => ValueArgs f ∧ ValueForm u ∧ ValueArgs u

private theorem valueAtDomain (eq : F = arrow D F) (h : Uses F g m D) : ValueForm m := by
  cases h with
  | var | lam => trivial
  | app op _ _ =>
    have bad := (arrowInj (op.symm.trans eq)).2
    exact False.elim (noInputLoop (bad ▸ eq))

theorem residualArguments (eq : F = arrow D F) (h : Uses F g m a) : ValueArgs m := by
  induction h with
  | var => trivial
  | lam _ ih => exact ih
  | app op _ arg hf hu =>
    have dom := (arrowInj (op.symm.trans eq)).1
    exact ⟨hf,valueAtDomain eq (dom ▸ arg),hu⟩

/-- A projection may return a captured variable after any finite lambda prefix. -/
def Projection : Term → Prop
  | .var _ => True
  | .lam b => Projection b
  | .app _ _ => False

def ProjectionArgs : Term → Prop
  | .var _ => True
  | .lam b => ProjectionArgs b
  | .app f u => ProjectionArgs f ∧ Projection u ∧ ProjectionArgs u

private noncomputable def values (v : Value) : Option (Value × Value) :=
  some ((split v).choose, (split v).choose_spec.choose)

private theorem fitValues : Fits values id := by
  intro i l r e; cases e; exact (split i).choose_spec.choose_spec

private theorem pairValues (eq : F = arrow D C) : values F = some (D,C) := by
  dsimp [values]
  obtain ⟨h,k⟩ := arrowInj ((split F).choose_spec.choose_spec.symm.trans eq)
  exact congrArg some (Prod.ext h k)

private theorem reachesFunction (eq : F = arrow D F) (h : Uses F g m a) (bad : ¬ Projection m) :
    ∃ w, Walk values a w F ∧ oddInputs w = false := by
  induction h with
  | var => exact False.elim (bad trivial)
  | lam _ ih =>
    obtain ⟨w,short,even⟩ := ih bad
    exact ⟨true :: w,.output (pairValues rfl) short,even⟩
  | app op _ _ _ _ =>
    obtain ⟨_,same⟩ := arrowInj (op.symm.trans eq)
    exact ⟨[],same ▸ Walk.nil,rfl⟩

theorem residualProjections (eq : F = arrow D F) (h : Uses F g m a) : ProjectionArgs m := by
  induction h with
  | var => trivial
  | lam _ ih => exact ih
  | app op _ arg hf hu =>
    refine ⟨hf,?_,hu⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨w,walk,even⟩ := reachesFunction eq arg bad
    exact noOddCycle fitValues (.input (pairValues op) walk) (by simp [oddInputs,even])

/-- λf d.(λu.(f (λx.d)) u) d. The assigned F and D both use recursive source rules. -/
def exampleTerm : Term := .lam (.lam (.app (.lam (.app (.app (.var 2) (.lam (.var 2))) (.var 0))) (.var 0)))

private abbrev srcF : Positive.Ty := .mu (.arr (.mu (.arr (.var 1) (.var 0))) (.var 0))
private abbrev srcD : Positive.Ty := .mu (.arr srcF (.var 0))

theorem exampleSource : Positive.HasType [] exampleTerm (.arr srcF (.arr srcD srcF)) := by
  have head : Positive.HasType [srcD,srcD,srcF] (.var 2) srcF := .var rfl rfl
  have proj : Positive.HasType [srcD,srcD,srcF] (.lam (.var 2)) srcD :=
    .fold rfl (.lam rfl (.var rfl rfl))
  have app1 : Positive.HasType [srcD,srcD,srcF] (.app (.var 2) (.lam (.var 2))) srcF :=
    .app (.unfold head) proj
  have funVal : Positive.HasType [srcD,srcF] (.lam (.app (.app (.var 2) (.lam (.var 2))) (.var 0))) srcF :=
    .fold rfl (.lam rfl (.app (.unfold app1) (.var rfl rfl)))
  exact .lam rfl (.lam rfl (.app (.unfold funVal) (.var rfl rfl)))

theorem exampleConsumer (e : Env) :
    ∃ F D, F = arrow D F ∧ D = arrow F D ∧ F ≠ D ∧ Uses F [] exampleTerm (arrow F (arrow D F)) := by
  let F := denote srcF e
  let D := denote srcD e
  have loop : F = arrow D F := unfoldValue (b := .arr (.mu (.arr (.var 1) (.var 0))) (.var 0)) rfl e
  have other : D = arrow F D := unfoldValue (b := .arr srcF (.var 0)) rfl e
  refine ⟨F,D,loop,other,fun same => noInputLoop (same ▸ loop),.lam (.lam (.app loop ?_ (.var rfl)))⟩
  conv => right; rw [loop]
  apply Uses.lam
  apply Uses.app loop _ (.var rfl)
  apply Uses.app loop (.var rfl)
  conv => right; rw [other]
  exact .lam (.var rfl)

theorem exampleTarget : Omega.Typable exampleTerm := by
  obtain ⟨_,_,_,_,_,h⟩ := exampleConsumer (fun _ _ => False)
  exact singleConsumerTypable h

end Problem5.Work.Q042SingleConsumer
