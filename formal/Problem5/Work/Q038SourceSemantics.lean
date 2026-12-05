import Problem5.Work.Q037UniversalObserver

namespace Problem5.Work.Q038SourceSemantics

open Positive

/-- False selects an arrow input, true an output. -/
abbrev Path := Nat → Bool
abbrev Value := Path → Prop
abbrev Env := Nat → Value

def Below (a b : Value) := ∀ p, a p → b p
def arrow (a b : Value) : Value := fun p =>
  if p 0 then b (fun n => p (n+1)) else ¬ a (fun n => p (n+1))

def push {α : Type} (e : Nat → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => e n

theorem arrowInj (eq : arrow a b = arrow c d) : a = c ∧ b = d := by
  classical
  constructor
  · funext p
    have h := congrFun eq (push p false)
    have neg : (¬ a p) ↔ ¬ c p := by simpa [arrow,push] using h
    exact propext ⟨fun ha => Classical.byContradiction (fun hn => neg.mpr hn ha),
      fun hc => Classical.byContradiction (fun hn => neg.mp hn hc)⟩
  · funext p
    have h := congrFun eq (push p true)
    simpa [arrow,push] using h

def least (f : Value → Value) : Value := fun p => ∀ v, Below (f v) v → v p
private theorem leastBelow (h : Below (f x) x) : Below (least f) x := fun _ h' => h' x h
private theorem leastOrder (h : ∀ x, Below (f x) (g x)) : Below (least f) (least g) :=
  fun _ hp v hv => hp v (fun q hq => hv q (h v q hq))

theorem leastFixed (mono : ∀ {x y}, Below x y → Below (f x) (f y)) : least f = f (least f) := by
  have pre : Below (f (least f)) (least f) := fun p hp v hv => hv p (mono (leastBelow hv) p hp)
  funext p
  exact propext ⟨leastBelow (mono pre) p, pre p⟩

def denote : Ty → Env → Value
  | .var i, e => e i
  | .arr a b, e => arrow (denote a e) (denote b e)
  | .mu b, e => least (fun x => denote b (push e x))

private def Vary (e e' : Env) (i : Nat) : Prop :=
  Below (e i) (e' i) ∧ ∀ j, j ≠ i → e j = e' j

private theorem varyPush (h : Vary e e' i) (x : Value) :
    Vary (push e x) (push e' x) (i+1) := by
  refine ⟨h.1, ?_⟩
  intro j ne
  cases j with
  | zero => rfl
  | succ j => exact h.2 j (fun eq => ne (congrArg Nat.succ eq))

def Direction (pos : Bool) (a b : Value) := if pos then Below a b else Below b a

private theorem varianceAux (t : Ty) {e e' : Env} (h : Vary e e' i)
    (sg : sameSign i pos t = true) : Direction pos (denote t e) (denote t e') := by
  induction t generalizing i pos e e' with
  | var j =>
    by_cases eq : j = i
    · subst j
      have yes : pos = true := by simpa [sameSign] using sg
      subst pos; exact h.1
    · rw [show denote (.var j) e = denote (.var j) e' from h.2 j eq]
      cases pos <;> exact fun _ hp => hp
  | arr a b ha hb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp sg
    have va := ha h sa
    have vb := hb h sb
    cases pos <;> intro p hp <;> cases bit : p 0
    all_goals simp only [denote,arrow,bit,Bool.false_eq_true,if_false,if_true] at hp ⊢
    · exact fun x => hp (va _ x)
    · exact vb _ hp
    · exact fun x => hp (va _ x)
    · exact vb _ hp
  | mu b ih =>
    cases pos <;> apply leastOrder <;> intro x <;> exact ih (varyPush h x) sg

theorem variance (h : Below x y) (sg : sameSign 0 pos t = true) :
    Direction pos (denote t (push e x)) (denote t (push e y)) :=
  varianceAux t (i := 0) ⟨h, fun | 0, ne => False.elim (ne rfl) | _+1, _ => rfl⟩ sg

theorem denoteRename (t : Ty) (r : Nat → Nat) (e : Env) :
    denote (t.rename r) e = denote t (fun i => e (r i)) := by
  induction t generalizing e r with
  | var => rfl
  | arr a b ha hb => simp only [Ty.rename,denote,ha,hb]
  | mu b ih =>
    apply congrArg least; funext x
    rw [ih]
    apply congrArg (denote b)
    funext i; cases i <;> rfl

theorem denoteSubst (t : Ty) (s : Nat → Ty) (e : Env) :
    denote (t.subst s) e = denote t (fun i => denote (s i) e) := by
  induction t generalizing e s with
  | var => rfl
  | arr a b ha hb => simp only [Ty.subst,denote,ha,hb]
  | mu b ih =>
    apply congrArg least; funext x
    rw [ih]
    apply congrArg (denote b)
    funext i
    cases i with
    | zero => rfl
    | succ i => exact denoteRename (s i) Nat.succ (push e x)

theorem unfoldValue (ok : valid (.mu b) = true) (e : Env) :
    denote (.mu b) e = denote (unfoldBody b) e := by
  rw [unfoldBody,denoteSubst]
  have fixed := leastFixed (f := fun x => denote b (push e x))
    (fun h => variance h (Bool.and_eq_true_iff.mp ok).2)
  refine fixed.trans (congrArg (denote b) ?_)
  funext i; cases i <;> rfl

/-- The initial equations for each occurrence, with one value per declaration. -/
def Equations (g : List Value) : Term → Value → Prop
  | .var i, a => g[i]? = some a
  | .lam m, a => ∃ x y, a = arrow x y ∧ Equations (x :: g) m y
  | .app f u, b => ∃ a, Equations g f (arrow a b) ∧ Equations g u a

theorem sourceEquations (h : HasType g m a) (e : Env) :
    Equations (g.map (fun t => denote t e)) m (denote a e) := by
  induction h with
  | var loc _ => simp only [Equations,List.getElem?_map,loc,Option.map_some]
  | lam _ _ ih => exact ⟨_,_,rfl,ih⟩
  | app _ _ hf hu => exact ⟨_,hf,hu⟩
  | fold ok _ ih => rwa [unfoldValue ok]
  | unfold src ih => rwa [← unfoldValue (Q001Basis.resultValid src)]

theorem noInputLoop (eq : a = arrow a b) : False := by
  have h := congrFun eq (fun _ => false)
  have bad : a (fun _ => false) ↔ ¬ a (fun _ => false) := Iff.of_eq h
  exact (fun hn => hn (bad.mpr hn)) (fun ha => bad.mp ha ha)

private theorem impossibleK (h : Equations g (Q037UniversalObserver.subject Term.kestrel) t) : False := by
  change Equations g (.app (.lam (.app (.var 0) (.lam (.var 0))))
    (.lam (.app (.app (.app (.var 0)
      (.lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.lam (.var 1))))))))
      (.lam (.var 0))) (.lam (.var 0))))) t at h
  simp only [Equations,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at h
  obtain ⟨a, ⟨k, r, outer, i, callK, ix, iy, identity, idyll⟩,
    z, result, operand, lastI,
    ⟨firstI, ⟨head, useZ, l, rest, headType, appl, code, restType, outerArg,
      callOuter, x, innerResult, outerLam, innerArg, callInner, y, occ, innerLam, sharesX⟩,
      firstX, firstY, firstType, firstSame⟩, lastX, lastY, lastType, lastSame⟩ := h
  grind only [→ arrowInj, → noInputLoop]

/-- This literal encoded K has no source derivation at any type in any context. -/
theorem encodedKExcluded : ¬ HasType g (Q037UniversalObserver.subject Term.kestrel) a :=
  fun h => impossibleK (sourceEquations h (fun _ _ => False))

theorem encodedKNotTypable : ¬ Positive.Typable (Q037UniversalObserver.subject Term.kestrel) :=
  fun ⟨_, _, _, h⟩ => encodedKExcluded h

theorem originalK : HasType [] Term.kestrel (.arr (.var 0) (.arr (.var 1) (.var 0))) :=
  .lam rfl (.lam rfl (.var rfl rfl))

/-- For M=I the exact observer application has the source type o→o. -/
theorem encodedI : HasType [] (Q037UniversalObserver.subject Term.identity) (.arr (.var 0) (.var 0)) := by
  let o := Ty.var 0
  let j := Ty.arr o o
  let h := Ty.arr (.arr j j) (.arr j j)
  let z := Ty.arr h h
  have head : HasType [z] (Q037UniversalObserver.codeHead Term.identity) h :=
    .lam rfl (.lam rfl (.app (.var rfl rfl) (.lam rfl (.var rfl rfl))))
  have op : HasType [] (Q037UniversalObserver.operand Term.identity) (.arr z j) :=
    .lam rfl (.app (.app (.app (.var rfl rfl) head) (.lam rfl (.var rfl rfl))) (.lam rfl (.var rfl rfl)))
  exact .app (.lam rfl (.app (.var rfl rfl) (.lam rfl (.var rfl rfl)))) op

end Problem5.Work.Q038SourceSemantics
