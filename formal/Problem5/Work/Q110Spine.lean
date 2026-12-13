import Problem5.Work.Q112GraphThirteen

namespace Problem5.Work.Q110Spine
open Q038SourceSemantics (Value arrow arrowInj Equations oddInputs sourceEquations)
open Q112GraphThirteen (SignedWalk noOddSignedCycle)

/-- Follow outputs only. Each step needs an actual arrow equation. -/
private inductive Out : Nat → Value → Value → Prop where
  | refl : Out 0 a a
  | step : Out n b c → Out (n+1) (arrow a b) c

private theorem chain (p : Out n x y) (q : Out m y z) : Out (m+n) x z := by
  induction p with
  | refl => exact q
  | step _ ih => exact .step (ih q)

private theorem tailOf (p : Out (n+1) (arrow x y) z) : Out n y z := by
  generalize h : arrow x y = a at p
  cases p with
  | step rest => exact (arrowInj h).2.symm ▸ rest

private theorem cancel (p : Out n a b) (q : Out m a c) (le : n ≤ m) : Out (m-n) b c := by
  induction p generalizing m with
  | refl => exact q
  | step _ ih =>
    cases m with
    | zero => omega
    | succ m => rw [Nat.add_sub_add_right]; exact ih (tailOf q) (by omega)

private theorem walk (p : Out n a b) :
    SignedWalk (fun v : Value => v) a (List.replicate n true) b := by
  induction p with
  | refl => exact .nil
  | step _ ih => rw [List.replicate_succ]; exact .output rfl ih

private theorem impossible (p : Out n a (arrow a b)) : False := by
  have even : oddInputs (List.replicate n true) = false := by
    clear p
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, oddInputs, ih]
  exact noOddSignedCycle (.input rfl (walk p)) (by rw [oddInputs, even]; rfl)

/-- A free head with p outputs from its declaration and q from the result.
    Both paths end at the same semantic value. -/
inductive Head where
  | localHead
  | free (i p q : Nat)

def bind : Head → Head
  | .free (i+1) p q => .free i p (q+1)
  | _ => .localHead

def applyOne : Head → Head
  | .free i p 0 => .free i (p+1) 0
  | .free i p (q+1) => .free i p q
  | .localHead => .localHead

def head : Term → Head
  | .var i => .free i 0 0
  | .lam b => bind (head b)
  | .app f _ => applyOne (head f)

private theorem paths (eqs : Equations g m v) (h : head m = .free i p q) :
    ∃ a b, g[i]? = some a ∧ Out p a b ∧ Out q v b := by
  induction m generalizing g v i p q with
  | var j =>
    cases h
    exact ⟨_,_,eqs,.refl,.refl⟩
  | lam b ih =>
    obtain ⟨x,y,rfl,body⟩ := eqs
    rw [head] at h
    cases r : head b with
    | localHead => rw [r] at h; contradiction
    | free j s t =>
      rw [r] at h
      cases j with
      | zero => contradiction
      | succ j =>
        cases h
        obtain ⟨a,c,atI,fst,snd⟩ := ih body r
        exact ⟨a,c,atI,fst,.step snd⟩
  | app f u ih _ =>
    obtain ⟨a,fn,_⟩ := eqs
    rw [head] at h
    cases r : head f with
    | localHead => rw [r] at h; contradiction
    | free j s t =>
      rw [r] at h
      obtain ⟨x,c,atI,fst,snd⟩ := ih fn r
      cases t with
      | zero =>
        cases h
        cases snd
        exact ⟨x,v,atI,by rw [Nat.add_comm]; exact chain fst (.step .refl),.refl⟩
      | succ t =>
        cases h
        exact ⟨x,c,atI,fst,tailOf snd⟩

/-- The argument must have passed strictly more outputs from a shared head
    whenever the function has no unmatched leading lambdas. -/
theorem more (eqs : Equations g (.app f u) v)
    (fn : head f = .free i p 0) (arg : head u = .free i r q) : p < r := by
  obtain ⟨a,hf,hu⟩ := eqs
  obtain ⟨x,b,atI,left,zero⟩ := paths hf fn
  cases zero
  obtain ⟨y,c,atJ,right,last⟩ := paths hu arg
  have same := Option.some.inj (atJ.symm.trans atI)
  subst y
  by_cases le : r ≤ p
  · exact False.elim (impossible (chain last (cancel right left le)))
  · omega

def conflict : Head → Head → Bool
  | .free i p 0, .free j r _ => i == j && decide (r ≤ p)
  | _, _ => false

def forbidden : Term → Bool
  | .var _ => false
  | .lam b => forbidden b
  | .app f u => conflict (head f) (head u) || forbidden f || forbidden u

private theorem clearRoot (eqs : Equations g (.app f u) v) :
    conflict (head f) (head u) = false := by
  unfold conflict
  split
  · rename_i i p j r q fn arg
    by_cases same : i = j
    · subst j
      simp [Nat.not_le.mpr (more eqs fn arg)]
    · simp [same]
  · rfl

private theorem clear (eqs : Equations g m v) : forbidden m = false := by
  induction m generalizing g v with
  | var => rfl
  | lam b ih => obtain ⟨_,_,_,body⟩ := eqs; exact ih body
  | app f u lf ru =>
    have ok := clearRoot eqs
    obtain ⟨_,fn,arg⟩ := eqs
    simp [forbidden,ok,lf fn,ru arg]

theorem necessary (pos : Positive.Typable m) : forbidden m = false := by
  obtain ⟨_,_,_,h⟩ := pos
  exact clear (sourceEquations h (fun _ _ => False))

open Positive

private def arrows : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => .arr (.var 0) (arrows n t)

private theorem validArrows (n : Nat) (ok : valid t = true) : valid (arrows n t) = true := by
  induction n <;> simp [arrows, valid, *]

/-- Apply a term to n copies of the same argument. -/
private def repeatArg (u : Term) : Nat → Term → Term
  | 0, m => m
  | n+1, m => repeatArg u n (.app m u)

private theorem repeatType (a : HasType g u (.var 0)) (fn : HasType g m (arrows n t)) :
    HasType g (repeatArg u n m) t := by
  induction n generalizing m with
  | zero => exact fn
  | succ n ih => exact ih (.app fn a)

private theorem repeatHead (n : Nat) (h : head m = .free i j 0) :
    head (repeatArg u n m) = .free i (j+n) 0 := by
  induction n generalizing m j with
  | zero => exact h
  | succ n ih =>
    rw [repeatArg,ih (j := j+1) (by rw [head,h]; rfl),Nat.add_right_comm]
    rfl

private def under (p k d : Nat) :=
  repeatArg (.var (d+1)) k (.app (repeatArg (.var (d+1)) p (.var d)) (.var (d+2)))

private def wrap (p k : Nat) : Nat → Nat → Term
  | 0, d => under p k d
  | q+1, d => .lam (wrap p k q (d+1))

private theorem wrapHead (p k q d : Nat) : head (wrap p k q d) = .free d (p+1+k) q := by
  induction q generalizing d with
  | zero =>
    unfold wrap under
    apply repeatHead
    rw [head, repeatHead (i := d) (j := 0) _ rfl, Nat.zero_add]
    rfl
  | succ q ih => rw [wrap,head,ih]; rfl

private def fnType (p k : Nat) (a : Ty) :=
  arrows p (.arr a (arrows k (.var 0)))

private theorem fnValid (p k : Nat) (ok : valid a = true) : valid (fnType p k a) = true :=
  validArrows p (Bool.and_eq_true_iff.mpr ⟨ok, validArrows k rfl⟩)

private theorem wrapType (p k q d : Nat) (ok : valid a = true)
    (x : g[d]? = some (fnType p k a)) (u : g[d+1]? = some (.var 0 : Ty))
    (y : g[d+2]? = some a) :
    HasType g (wrap p k q d) (arrows q (.var 0)) := by
  induction q generalizing g d with
  | zero =>
    have arg : HasType g (.var (d+1)) (.var 0) := .var u rfl
    have h : HasType g (.var d) (fnType p k a) := .var x (fnValid p k ok)
    exact repeatType (n := k) arg (.app (repeatType (n := p) arg h) (.var y ok))
  | succ q ih =>
    apply HasType.lam rfl
    exact ih (d+1) x u y

/-- The inequality is exact for these three numbers. The witness can be
    closed by abstracting its three free variables. -/
theorem realizable (p r q : Nat) :
    (∃ f u, head f = .free 0 p 0 ∧ head u = .free 0 r q ∧
      ∃ t, HasType [] (Q001Basis.closeTerm 3 (.app f u)) t) ↔ p < r := by
  constructor
  · rintro ⟨f,u,fn,arg,_,typed⟩
    have eqs := sourceEquations typed (fun _ _ => False)
    obtain ⟨_,_,_,_,_,_,_,_,_,body⟩ := eqs
    exact more body fn arg
  · intro le
    obtain ⟨k,rfl⟩ : ∃ k, r = p+1+k := ⟨r-(p+1),by omega⟩
    let a := arrows q (.var 0)
    let x := fnType p k a
    have va : valid a = true := validArrows q rfl
    have vx : valid x = true := fnValid p k va
    have typed : HasType [x,.var 0,a] (.app (repeatArg (.var 1) p (.var 0))
        (wrap p k q 0)) (arrows k (.var 0)) :=
      .app (repeatType (n := p) (.var rfl rfl) (.var rfl vx)) (wrapType p k q 0 va rfl rfl rfl)
    refine ⟨_,_,?_,wrapHead ..,Q001Basis.closePositive typed (by simp [vx,va,valid])⟩
    rw [repeatHead (i := 0) (j := 0) _ rfl,Nat.zero_add]

theorem controls :
    forbidden (.app (.app (.var 0) (.var 1)) (.var 0)) = true ∧
    forbidden (.app (.var 0) (.lam (.var 1))) = true ∧
    forbidden (.app (.var 0) (.app (.lam (.var 1)) (.var 1))) = true ∧
    forbidden (.app (.var 0) Term.identity) = false ∧
    forbidden Term.two = false := by decide +kernel

end Problem5.Work.Q110Spine
