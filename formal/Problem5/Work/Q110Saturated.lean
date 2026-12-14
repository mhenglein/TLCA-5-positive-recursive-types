import Problem5.Work.Q110Head

namespace Problem5.Work.Q110Saturated
open Omega
open Q001Basis (Steps InScope lamSteps appSteps appendSteps)
open Q013 (renameTerm substTerm)
open Q039LinearExpansion (Context nodes redex undoRen nodesRen Separates)
open Q036MarkerRemoval (erase? eraseCertificate)
open Q110Head (Least)

/-- Both projections restore the type of the first argument. K adds a fresh binder. -/
inductive Projection where
  | I | K

def Projection.term : Projection → Term
  | .I => Term.identity
  | .K => Term.kestrel

private def wrap : Projection → Term → Term
  | .I, u => u
  | .K, u => .lam (renameTerm Nat.succ u)

private def poly : Projection → Ty
  | .I => .all .star (.arr (.var 0) (.var 0))
  | .K => .all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))

private theorem polyTyped (p : Projection) : HasType d g p.term (poly p) := by
  cases p with
  | I => exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  | K => exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))

private theorem shiftPoly (p : Projection) : (poly p).rename Nat.succ = poly p := by
  cases p <;> rfl

private theorem selectK (loc : g[i]? = some (poly .K)) (ka : HasKind d a .star)
    (kb : HasKind d b .star) : HasType d g (.var i) (.arr a (.arr b a)) := by
  have x : HasType d g (.var i) (poly .K) :=
    .var loc (Q012.resultKind (polyTyped (g := g) .K))
  have once : HasType d g (.var i) (.all .star (.arr (a.rename Nat.succ)
      (.arr (.var 0) (a.rename Nat.succ)))) := .inst x ka
  have back : instantiate (a.rename Nat.succ) b = a := by
    rw [instantiate, Q006Confluence.tySR]
    exact Q006Confluence.tyIdentity a
  have twice := HasType.inst once kb
  simp only [instantiate, Ty.subst] at back twice
  rw [back] at twice
  exact twice

private abbrev Env := List Ty → List Ty → Prop
private abbrev Shift (g : List Ty) := g.map (Ty.rename Nat.succ)
private def Stable (E : Env) := ∀ {g w}, E g w → E (Shift g) (Shift w)
private def Lift (E : Env) (m t : Term) :=
  ∀ {d g w a}, HasType d g m a → E g w → HasType d w t a

private theorem appLift (stable : Stable E) (left : Lift E f f') (right : Lift E u u') :
    Lift E (.app f u) (.app f' u') := by
  intro d g w a h env
  generalize eq : Term.app f u = m at h
  induction h generalizing w with
  | app hf hu _ _ => cases eq; exact .app (left hf env) (right hu env)
  | lam | var => contradiction
  | gen _ ih => exact .gen (ih (stable env) eq)
  | inst _ ka ih => exact .inst (ih env eq) ka
  | conv _ e ka ih => exact .conv (ih env eq) e ka

private theorem lamLift (stable : Stable E) (body : Lift F b b')
    (cons : ∀ {g w}, E g w → ∀ a, F (a :: g) (a :: w)) :
    Lift E (.lam b) (.lam b') := by
  intro d g w a h env
  generalize eq : Term.lam b = m at h
  induction h generalizing w with
  | lam ka hb _ => cases eq; exact .lam ka (body hb (cons env _))
  | app | var => contradiction
  | gen _ ih => exact .gen (ih (stable env) eq)
  | inst _ ka ih => exact .inst (ih env eq) ka
  | conv _ e ka ih => exact .conv (ih env eq) e ka

private def Insert (p : Projection) (r : Nat → Nat) (i : Nat) : Env :=
  fun g w => (∀ j, w[r j]? = g[j]?) ∧ w[i]? = some (poly p)

private theorem stableInsert : Stable (Insert p r i) := by
  intro g w e
  exact ⟨fun j => by simp [Shift,e.1],by simp [Shift,e.2,shiftPoly]⟩

private theorem varLift : Lift (Insert p r i) (.var j) (.var (r j)) := by
  intro d g w a h env
  exact Q039LinearExpansion.weakenRen h r env.1

/-- Even in the presence of generalization, we need only the result
of the retyped argument at the point of lambda introduction. -/
private theorem callLift (arg : Lift (Insert p r i) u t) :
    Lift (Insert p r i) (wrap p u) (.app (.var i) t) := by
  intro d g w a h env
  cases p with
  | I =>
    have x : HasType d w (.var i) (poly .I) :=
      .var env.2 (Q012.resultKind (polyTyped (g := w) .I))
    exact .app (.inst x (Q012.resultKind h)) (arg h env)
  | K =>
    change HasType d g (.lam (renameTerm Nat.succ u)) a at h
    generalize eq : Term.lam (renameTerm Nat.succ u) = m at h
    induction h generalizing w with
    | var | app => contradiction
    | @lam _ _ old _ _ ka hb _ =>
      cases eq
      have inner := undoRen (g := old) hb u Nat.succ rfl (fun _ => rfl)
      exact .app (selectK env.2 (Q012.resultKind inner) ka) (arg inner env)
    | gen _ ih => exact .gen (ih (stableInsert env) eq)
    | inst _ ka ih => exact .inst (ih env eq) ka
    | conv _ e ka ih => exact .conv (ih env eq) e ka

private structure Removal (p : Projection) (r : Nat → Nat) (i : Nat) (n t : Term) : Prop where
  size : nodes n ≤ nodes t
  path : ∀ (s : Nat → Term), (∀ j, s (r j) = .var j) → s i = p.term → Steps (substTerm s t) n
  restore : Lift (Insert p r i) n t

private theorem remove (p : Projection) (mark : Q012.Marked r i m t) :
    ∃ n, Removal p r i n t := by
  induction mark with
  | @var _ _ j =>
    refine ⟨.var j, Nat.le_refl _, ?_, varLift⟩
    intro s e _
    rw [substTerm,e]
    exact .refl
  | @lam r i _ _ _ ih =>
    obtain ⟨n,sub⟩ := ih
    refine ⟨.lam n, Nat.add_le_add_right sub.size 1, ?_,
      lamLift (E := Insert p r i) (F := Insert p (upRen r) (i+1)) stableInsert sub.restore ?_⟩
    · intro s e hit
      apply lamSteps
      apply sub.path
      · intro j
        cases j with
        | zero => rfl
        | succ j => simp [upRen,e,renameTerm]
      · change renameTerm Nat.succ (s _) = _
        rw [hit]; cases p <;> rfl
    · intro g w env a
      refine ⟨?_, env.2⟩
      intro j
      cases j with
      | zero => rfl
      | succ j => exact env.1 j
  | @app r i _ _ _ _ _ _ left right =>
    obtain ⟨a,ha⟩ := left
    obtain ⟨b,hb⟩ := right
    exact ⟨.app a b, Nat.add_le_add_right (Nat.add_le_add ha.size hb.size) 1,
      fun s e hit => appSteps (ha.path s e hit) (hb.path s e hit),
      appLift (E := Insert p r i) stableInsert ha.restore hb.restore⟩
  | mark _ ih =>
    obtain ⟨n,sub⟩ := ih
    refine ⟨wrap p n,?_,?_,callLift sub.restore⟩
    · have := sub.size
      cases p <;> simp only [wrap,nodes,nodesRen] <;> omega
    · intro s e hit
      rw [substTerm,substTerm,hit]
      apply appendSteps (appSteps .refl (sub.path s e hit))
      cases p with
      | I => exact .next (Q013.Beta.root (b := .var 0)) .refl
      | K => exact .next (Q013.Beta.root (b := .lam (.var 1))) .refl

private abbrev Back (m n : Term) := Lift Eq n m

private theorem contextual (c : Context) (h : Back m n) : Back (c.fill m) (c.fill n) := by
  have stable : Stable Eq := by intro g w e; rw [e]
  have refl (v : Term) : Lift Eq v v := by intro d g w a typed e; exact e ▸ typed
  induction c with
  | hole => exact h
  | lam _ ih => exact lamLift (E := Eq) (F := Eq) stable ih (fun e _ => by rw [e])
  | left _ _ ih => exact appLift (E := Eq) stable ih (refl _)
  | right _ _ ih => exact appLift (E := Eq) stable (refl _) ih

private theorem pathIn (c : Context) (h : Steps m n) : Steps (c.fill m) (c.fill n) := by
  induction c with
  | hole => exact h
  | lam _ ih => exact lamSteps ih
  | left _ _ ih => exact appSteps ih .refl
  | right _ _ ih => exact appSteps .refl ih

private theorem smaller (c : Context) (h : nodes n < nodes m) :
    nodes (c.fill n) < nodes (c.fill m) := by
  induction c <;> simp only [Context.fill,nodes] <;> omega

/-- All occurrences of the shared variable have a first argument.
The given term may be open. Both contexts and the exact result type
are preserved in the reverse direction for unrestricted Fω. -/
theorem shorten (c : Context) (p : Projection) (applied : erase? 0 b = some m) :
    ∃ n, Steps (c.fill (redex b p.term)) n ∧ nodes n < nodes (c.fill (redex b p.term)) ∧
      ∀ {d g a}, HasType d g n a → HasType d g (c.fill (redex b p.term)) a := by
  obtain ⟨n,h⟩ := remove p (eraseCertificate.mp applied)
  have path : Steps (redex b p.term) n :=
    .next .root (h.path _ (fun _ => rfl) rfl)
  have size : nodes n < nodes (redex b p.term) := by
    have := h.size
    simp only [nodes]; omega
  have back : Back (redex b p.term) n := by
    intro d g w a ht e
    subst w
    have u := polyTyped (d := d) (g := g) p
    exact .app (.lam (Q012.resultKind u) (h.restore ht ⟨fun _ => rfl,rfl⟩)) u
  exact ⟨c.fill n,pathIn c path,smaller c size,fun ht => contextual c back ht rfl⟩

local macro "openSource%" : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore `Problem5.Work.Q110OuterCall
    `Problem5.Work.Q110OuterCall.openSource)

/-- At least one use as a value is necessary in every context. -/
theorem necessary (c : Context) (p : Projection) (h : Least (c.fill (redex b p.term))) :
    erase? 0 b = none := by
  cases row : erase? 0 b with
  | none => rfl
  | some m =>
    obtain ⟨n,steps,lt,back⟩ := shorten c p row
    obtain ⟨g,a,len,ok,pos⟩ := openSource%
      (show InScope 0 (Q001Basis.closeTerm 0 _) from h.closed) h.sep.1
    have reduce {v w} (s : Steps v w) (t : Positive.HasType g v a) : Positive.HasType g w a := by
      induction s with
      | refl => exact t
      | next step _ ih => exact ih (Q039LinearExpansion.Source.reduction t step)
    have ty := reduce steps pos
    have closed := Q001Basis.scopeOfPositive ty
    rw [len] at closed
    have sep : Separates n := by
      refine ⟨⟨g,a,ok,ty⟩,?_⟩
      rintro ⟨d,w,t,good,target⟩
      exact h.sep.2 ⟨d,w,t,good,back target⟩
    exact False.elim ((Nat.not_le_of_lt lt) (h.least _ closed sep))

/-- An occurrence outside the immediate function position of an application.
At a longer spine x u v the inner application consumes the occurrence. -/
def bare (i : Nat) : Term → Bool
  | .var j => i == j
  | .lam b => bare (i+1) b
  | .app f u => (decide (f ≠ .var i) && bare i f) || bare i u

local macro "readIndex%" : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore `Problem5.Work.Q036MarkerRemoval
    `Problem5.Work.Q036MarkerRemoval.readIndex)

private theorem hole (i j : Nat) : readIndex% i j = none ↔ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact iff_of_true rfl rfl
    | succ j => exact iff_of_false (by intro h; cases h) (by omega)
  | succ i ih =>
    cases j with
    | zero => exact iff_of_false (by intro h; cases h) (by omega)
    | succ j =>
      change (Nat.succ <$> readIndex% i j) = none ↔ i+1 = j+1
      simp [ih]

theorem bareExact (b : Term) (i : Nat) : erase? i b = none ↔ bare i b = true := by
  induction b generalizing i with
  | var j => simp [erase?,bare,hole]
  | lam b ih => simp [erase?,bare,ih]
  | app f u left right =>
    rw [erase?,bare, Bool.or_eq_true, Bool.and_eq_true, ← left, ← right]
    cases arg : erase? i u with
    | none => simp
    | some v =>
      by_cases eq : f = .var i
      · simp [eq]
      · cases fn : erase? i f <;> simp [eq]

theorem bareRequired (c : Context) (p : Projection) (h : Least (c.fill (redex b p.term))) :
    bare 0 b = true := (bareExact b 0).mp (necessary c p h)

theorem controls :
    bare 0 Q036MarkerRemoval.nestedDisjoint = false ∧
    bare 0 (.lam (.app (.var 0) (.var 1))) = true ∧
    bare 0 (.lam (.app (.var 1) (.var 0))) = false ∧
    bare 0 (.app (.app (.var 0) (.var 1)) (.var 2)) = false ∧
    bare 0 (.app (.var 0) (.var 0)) = true ∧
    bare 0 (.lam (.var 0)) = false := by decide +kernel

end Problem5.Work.Q110Saturated
