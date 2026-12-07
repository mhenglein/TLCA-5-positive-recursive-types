import Problem5.Work.Q072CanonicalCut

namespace Problem5.Work.Q080HeadUse

open Q038SourceSemantics (Site)
open Q072CanonicalCut (Laws)
open Q001Basis (InScope)

/-- The variable at the head of a neutral application spine. -/
def headVar : Term → Option Nat
  | .var i => some i
  | .lam _ => none
  | .app f _ => headVar f

def underAllow (allow : Nat → Prop) : Nat → Prop
  | 0 => True
  | i+1 => allow i

/-- An opaque binder can occur as a value, but cannot head a nonempty application. -/
def CallsAllowed (allow : Nat → Prop) : Term → Prop
  | .var _ => True
  | .lam b => CallsAllowed (underAllow allow) b
  | .app f u =>
      CallsAllowed allow f ∧ CallsAllowed allow u ∧
        match headVar f with
        | some i => allow i
        | none => True

private theorem calledHead {l : Site m → V} (laws : Laws e p use g m l) (sc : InScope n m)
    (head : headVar m = some i) (call : use (l .result)) :
    ∃ v, i < n ∧ g[i]? = some v ∧ use v := by
  induction m with
  | var j =>
    change some j = some i at head
    obtain rfl := Option.some.inj head
    exact ⟨_,sc,laws,call⟩
  | lam b _ => cases head
  | app f u ih _ => exact ih laws.2.2.1 sc.1 head laws.1

/-- A call at any depth comes from an actual function site in the literal annotation. -/
theorem callsOfLaws {l : Site m → V} (laws : Laws e p use g m l) (sc : InScope n m)
    (allowed : ∀ i v, i < n → g[i]? = some v → use v → allow i) : CallsAllowed allow m := by
  induction m generalizing g n allow with
  | var => trivial
  | lam b ih =>
    apply ih laws.2.2 sc
    intro i v lt loc used
    cases i with
    | zero => trivial
    | succ i => exact allowed i v (by omega) loc used
  | app f u ihf ihu =>
    refine ⟨ihf laws.2.2.1 sc.1 allowed,ihu laws.2.2.2 sc.2 allowed,?_⟩
    cases h : headVar f with
    | none => trivial
    | some i =>
      obtain ⟨v,lt,loc,used⟩ := calledHead laws.2.2.1 sc.1 h laws.1
      exact allowed i v lt loc used

end Problem5.Work.Q080HeadUse
