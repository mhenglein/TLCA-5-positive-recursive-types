import Problem5.Work.Q110Sixteen

namespace Problem5.Work.Q110SixteenCuts
open Q001Basis (InScope)
open Q039LinearExpansion
open Q110Head (Least)
open Q031FixedObserver (occurrences)

local macro "inside%" mod:ident id:ident : term => do
  let base := `Problem5.Work ++ mod.getId
  return Lean.mkIdent (Lean.mkPrivateNameCore base (base ++ id.getId))

private theorem closedAfter (h : Least m) (step : Q013.Beta m n) : InScope 0 n := by
  obtain ⟨g,_,len,_,p⟩ := (inside% Q110OuterCall openSource) (show InScope 0 (Q001Basis.closeTerm 0 m) from h.closed) h.sep.1
  rw [← len]
  exact Q001Basis.scopeOfPositive (Source.reduction p step)

private theorem noStep (h : Least m) (s : Step m n) : False := by
  obtain ⟨sep,lt⟩ := shrinkSeparator h.sep s
  exact (Nat.not_le_of_lt lt) (h.least _ (closedAfter h s.beta) sep)

theorem noVariable (c : Context) (h : Least (c.fill (redex b (.var i)))) : False := by
  have s := Q061AliasExpansion.inContext (b := b) c (Nat.lt_succ_self i)
  obtain ⟨g,t,ok,hp⟩ := h.sep.1
  have sep : Separates (c.fill (contract b (.var i))) :=
    ⟨⟨g,t,ok,Source.reduction hp s.beta⟩, fun ht => h.sep.2 ((Q061AliasExpansion.typableIff s).mpr ht)⟩
  have := h.least _ (closedAfter h s.beta) sep
  have := s.size
  omega

theorem noClosedErase (c : Context) (h : Least (c.fill (redex b u)))
    (zero : occurrences 0 b = 0) (sc : InScope 0 u) : False := by
  have pos : Positive.Typable u :=
    (inside% Q039LinearExpansion sourceChild)
      ((inside% Q039LinearExpansion Context.sourceInside) c h.sep.1) (inside% Q039LinearExpansion Child.right)
  have avail : Omega.Typable u := by
    apply Classical.byContradiction
    intro bad
    have le := h.least u sc ⟨pos,bad⟩
    have size := (inside% Q039LinearExpansion Context.sizeBound) c (redex b u)
    simp only [redex,nodes] at size le
    omega
  exact noStep h (c.liftStep (.erase zero (fun _ _ => closedArgument sc avail)))

def fits (k : Nat) : Term → Bool
  | .var i => decide (i < k)
  | .lam b => fits (k+1) b
  | .app f u => fits k f && fits k u

private theorem scope (ok : fits k m = true) : InScope k m := by
  induction m generalizing k with
  | var i => exact (of_decide_eq_true ok : i < k)
  | lam _ ih => exact ih (k := k+1) ok
  | app _ _ f u =>
    rw [fits, Bool.and_eq_true] at ok
    exact ⟨f ok.1,u ok.2⟩

def reducible (b u : Term) : Bool :=
  !Q110Head.nonvariable u || decide (occurrences 0 b = 1) ||
    (decide (occurrences 0 b = 0) && fits 0 u)

def cut : Term → Bool
  | .var _ => false
  | .lam b => cut b
  | .app f u => (match f with | .lam b => reducible b u | _ => false) || cut f || cut u

private theorem found (hit : cut m = true) :
    ∃ (c : Context) (b u : Term), m = c.fill (redex b u) ∧ reducible b u = true := by
  induction m with
  | var => contradiction
  | lam _ ih =>
    obtain ⟨c,b,u,rfl,ok⟩ := ih hit
    exact ⟨.lam c,b,u,rfl,ok⟩
  | app f u ihf ihu =>
    rw [cut.eq_def, Bool.or_eq_true_iff, Bool.or_eq_true_iff] at hit
    rcases hit with (site|left)|right
    · cases f with
      | lam b => exact ⟨.hole,b,u,rfl,site⟩
      | var | app => contradiction
    · obtain ⟨c,b,v,rfl,ok⟩ := ihf left
      exact ⟨.left c u,b,v,rfl,ok⟩
    · obtain ⟨c,b,v,rfl,ok⟩ := ihu right
      exact ⟨.right f c,b,v,rfl,ok⟩

theorem necessary (h : Least m) : cut m = false := by
  cases hit : cut m with
  | false => rfl
  | true =>
    obtain ⟨c,b,u,rfl,ok⟩ := found hit
    simp only [reducible,Bool.or_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq] at ok
    exfalso
    rcases ok with (var|linear)|⟨zero,sc⟩
    · cases u with
      | var => exact noVariable c h
      | app | lam => contradiction
    · exact noStep h (c.liftStep (.linear linear))
    · exact noClosedErase c h zero (scope sc)

theorem controls :
    cut (.lam (redex (.var 1) (.app (.var 0) (.var 0)))) = false ∧
    cut (.lam (redex (.var 1) Term.identity)) = true ∧
    cut (.lam (redex (.app (.var 0) (.var 0)) (.var 0))) = true ∧
    cut (.lam (redex (.var 0) (.app (.var 0) (.var 0)))) = true := by decide +kernel

end Problem5.Work.Q110SixteenCuts
