import Problem5.Work.Q070ArrowInstantiation

namespace Problem5.Work.Q070ExactFailure

open Omega Q043ConsumerSets
open Q067ErasingProbe (P)
open Q025UniversalDomains (bottom)

/-- The literal identity has P → (B → B) in strict System F. Its variable
    occurrence specializes P = ∀X.X→X at the closed argument B = ∀X.X. -/
theorem sourceIdentity (d : List Kind) :
    SystemF d [] Term.identity (.arr P (.arr bottom bottom)) := by
  have p : Proper d P := .all (.arr (.var rfl) (.var rfl))
  have b : Proper d bottom := .all (.var rfl)
  have k : SystemF d [P] (.var 0) P := .var rfl p
  exact .lam p (SystemF.inst k b)

/-- For every target kind context and translation environment, the same
    identity has no typing at the exact translated result. Both source types
    are closed, so the environment can be arbitrary. -/
theorem translatedIdentityImpossible (d : List Kind) (ρ : Nat → Ty) :
    ¬ HasType d [] Term.identity (Q070ArrowInstantiation.tr ρ (.arr P (.arr bottom bottom))) := by
  let u := Ty.arr (.var 1) (.var 0)
  let e := Q067ErasingProbe.arrows
  let q := Q026Telescope.telescope [.star, .star] (.arr u u)
  change ¬ HasType d [] Term.identity (.arr q (.arr e e))
  intro h
  have ku : HasKind (.star :: .star :: d) u .star := .arr (.var rfl) (.var rfl)
  have kq : HasKind d q .star := .all (.all (.arr ku ku))
  have ke : HasKind d e .star := .all (.all ku)
  obtain ⟨_, _, _, _, left, _⟩ :=
    (Q026Telescope.manyArrow d [.star, .star] u u e e kq ke ke).mp h
  -- The matched left endpoint still starts with an arrow, while e starts with ∀.
  exact Q006Confluence.arrNotAll left

end Problem5.Work.Q070ExactFailure
