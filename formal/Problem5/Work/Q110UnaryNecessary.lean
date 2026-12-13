import Problem5.Work.Q110UnaryPositive

namespace Problem5.Work.Q110UnaryNecessary
open Q001Basis Q110UnarySurface Q110UnaryPositive

/-- Every application has a variable as its immediate operator. -/
def Unary : Term → Prop
  | .var _ => True
  | .lam b => Unary b
  | .app (.var _) u => Unary u
  | .app _ _ => False

/-- Track the index of f independently of the marked binders. -/
def Inputs (i : Nat) : Term → Prop
  | .var _ => True
  | .lam b => Inputs (i+1) b
  | .app (.var j) u =>
    (i = j → match u with | .app _ _ => False | _ => True) ∧ Inputs i u
  | .app _ _ => False

/-- Mark only the first lambda of a supplied argument. Report a call
    when its operator refers to any such binder. -/
def Calls (Γ : List Mark) : Term → Prop
  | .var _ => False
  | .lam b => Calls (.ordinary :: Γ) b
  | .app (.var i) (.lam b) =>
    Γ[i]? = some .rigid ∨
      Calls ((match Γ[i]? with | some .callback => .rigid | _ => .ordinary) :: Γ) b
  | .app (.var i) u => Γ[i]? = some .rigid ∨ Calls Γ u
  | .app _ _ => False

private theorem ordinary (m : Term) (sc : InScope n m) (h : Unary m) :
    Safe (List.replicate n .ordinary) m := by
  induction m generalizing n with
  | var i =>
    have e : i < n := sc
    exact .leaf (tag := .ordinary) (by simp [e])
  | lam b ih =>
    have t := ih (n := n+1) sc h
    rw [List.replicate_succ] at t
    exact .lam t
  | app f u _ ih =>
    cases f with
    | var i =>
      have e : i < n := sc.1
      exact .call (by simp [e]) (ih sc.2 h)
    | lam | app => contradiction

private def AtIndex (Γ : List Mark) (i : Nat) :=
  ∀ j : Nat, Γ[j]? = some .callback ↔ i = j

private theorem bump (ok : AtIndex Γ i) (a : Mark) (ne : a ≠ .callback) :
    AtIndex (a :: Γ) (i+1) := by
  intro j
  cases j with
  | zero => simp [ne]
  | succ j => simpa using ok j

private theorem translate (m : Term) (sc : InScope Γ.length m) (ok : AtIndex Γ i)
    (h : Unary m) (arg : Inputs i m) (off : ¬ Calls Γ m) : Client Γ m := by
  cases m with
  | var j => exact .leaf (getElem?_pos Γ j (show j < Γ.length from sc))
  | lam b =>
    exact .lam (translate b sc (bump ok .ordinary (by intro e; contradiction)) h arg off)
  | app f u =>
    cases f with
    | lam | app => contradiction
    | var j =>
      have e : j < Γ.length := sc.1
      have loc := getElem?_pos Γ j e
      rw [Inputs.eq_def] at arg
      rw [Unary] at h
      cases tag : Γ[j] with
      | ordinary =>
        rw [tag] at loc
        apply Client.call loc
        apply translate u sc.2 ok h arg.2
        cases u <;> simp [Calls,loc] at off ⊢ <;> exact off
      | rigid =>
        rw [tag] at loc
        exfalso
        apply off
        cases u <;> exact .inl loc
      | callback =>
        rw [tag] at loc
        have allowed := arg.1 ((ok j).mp loc)
        cases u with
        | var l => exact .pass loc (getElem?_pos Γ l (show l < Γ.length from sc.2))
        | app => contradiction
        | lam b =>
          apply Client.supply loc
          apply translate b sc.2 (bump ok .rigid (by intro e; contradiction)) h arg.2
          simpa [Calls,loc] using off
termination_by structural m

private theorem unclose (k : Nat) (h : InScope 0 (closeTerm k m)) : InScope k m := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih => exact ih (m := .lam m) h

/-- Under just the unary shape and input restrictions, a separator has a
    call to a binder introduced by a lambda argument of f. -/
theorem necessary {k : Nat} (cb : Unary b) (cl : Unary c) (args : Inputs 0 c)
    (sc : InScope 0 (closeTerm k (.app (.lam c) (.lam b))))
    (pos : Positive.Typable (closeTerm k (.app (.lam c) (.lam b))))
    (neg : ¬ Omega.Typable (closeTerm k (.app (.lam c) (.lam b)))) :
    Calls (.callback :: List.replicate k .ordinary) c := by
  apply Classical.byContradiction
  intro off
  have scope := unclose k sc
  have body := ordinary b (n := k+1) scope.2 cb
  rw [List.replicate_succ] at body
  apply neg
  apply Q110UnaryPositive.typable body _ pos
  apply translate c _ _ cl args off
  · simpa using (show InScope (k+1) c from scope.1)
  · intro j
    cases j with
    | zero => simp
    | succ j => simp [List.getElem?_replicate]

end Problem5.Work.Q110UnaryNecessary
