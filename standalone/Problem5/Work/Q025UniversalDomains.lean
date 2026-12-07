import Problem5.Work.Q020Spine
import Problem5.Omega
import Problem5.Work.Q001Basis
import Problem5.Work.Q006Confluence
import Problem5.Syntax
import Problem5.Positive
import Problem5.Target
namespace Problem5.Work.Q025UniversalDomains
open Omega Q006Confluence Q020Spine
private theorem stepKind (hp : Par a b) (hk : HasKind d a k) : HasKind d b k := by
  induction hp generalizing d k with
  | var => exact hk
  | arr _ _ ihl ihr =>
    cases hk with | arr hl hr => exact .arr (ihl hl) (ihr hr)
  | all _ ih =>
    cases hk with | all h => exact .all (ih h)
  | abs _ ih =>
    cases hk with | abs h => exact .abs (ih h)
  | app _ _ ihf iha =>
    cases hk with | app hf ha => exact .app (ihf hf) (iha ha)
  | beta _ _ ihb iha =>
    cases hk with
    | app hf ha =>
      cases hf with
      | abs hb =>
        apply Q001Basis.kindSub (ihb hb)
        intro i l loc
        cases i with
        | zero =>
          have eq := Option.some.inj loc
          cases eq
          exact iha ha
        | succ i => exact .var loc
private theorem manyKind (hp : Star a b) (hk : HasKind d a k) : HasKind d b k := by
  induction hp with
  | refl => exact hk
  | tail _ h ih => exact stepKind h ih
/-- Conversion to an actual constructor normal form preserves kind, even through raw expansions. -/
theorem normalKind (ku : HasKind d u k) (hn : BetaNormal n) (un : Conv u n) : HasKind d n k := by
  obtain ⟨w,hw,hnw⟩ := convJoin un
  cases normalStarEq hn hnw
  exact manyKind hw ku
end Problem5.Work.Q025UniversalDomains
