import Problem5.Work.Q015Reduction

/-!
# Q020 finite leading-lambda bound

The main theorem uses Q015's checked λ-view generation interface. Constructor
normalization existence is intentionally a separate premise.
-/

namespace Problem5.Work.Q020Spine

open Problem5
open Problem5.Omega
open Problem5.Work.Q006Confluence
open Problem5.Work.Q015Reduction

/-! A structural normal-form predicate for constructor β-reduction. -/
inductive BetaNormal : Ty → Prop where
  | var : BetaNormal (.var n)
  | arr : BetaNormal a → BetaNormal b → BetaNormal (.arr a b)
  | all : BetaNormal b → BetaNormal (.all k b)
  | abs : BetaNormal b → BetaNormal (.abs k b)
  | app : BetaNormal f → BetaNormal a →
      (∀ k b, f ≠ .abs k b) → BetaNormal (.app f a)

def leadingLambdas : Term → Nat
  | .var _ => 0
  | .lam m => leadingLambdas m + 1
  | .app _ _ => 0

/-- Number of arrows on the right spine, skipping universal binders. -/
def arrowSpine : Ty → Nat
  | .arr _ b => arrowSpine b + 1
  | .all _ b => arrowSpine b
  | _ => 0

theorem normalParEq {t u : Ty} (hn : BetaNormal t) (h : Par t u) : u = t := by
  induction hn generalizing u with
  | var =>
    cases h
    rfl
  | arr hna hnb iha ihb =>
    cases h with
    | arr ha hb =>
      cases iha ha
      cases ihb hb
      rfl
  | all hnb ih =>
    cases h with
    | all hb =>
      cases ih hb
      rfl
  | abs hnb ih =>
    cases h with
    | abs hb =>
      cases ih hb
      rfl
  | app hnf hna noAbs ihf iha =>
    cases h with
    | app hf ha =>
      cases ihf hf
      cases iha ha
      rfl
    | beta hb ha =>
      exact False.elim (noAbs _ _ rfl)

theorem normalStarEq {t u : Ty} (hn : BetaNormal t) (h : Star t u) : u = t := by
  induction h with
  | refl => rfl
  | tail h step ih =>
    cases ih
    exact normalParEq hn step

theorem normalArrView {n a b : Ty} (hn : BetaNormal n)
    (h : Conv n (.arr a b)) :
    ∃ c d, n = .arr c d ∧ Conv a c ∧ Conv b d := by
  obtain ⟨w, hnw, hav⟩ := convJoin h
  have ew : w = n := normalStarEq hn hnw
  cases ew
  obtain ⟨c, d, rfl, hac, hbd⟩ := starArrInv hav
  exact ⟨c, d, rfl, starToConv hac, starToConv hbd⟩

theorem normalAllView {n : Ty} {k : Kind} {b : Ty} (hn : BetaNormal n)
    (h : Conv n (.all k b)) :
    ∃ c, n = .all k c ∧ Conv b c := by
  obtain ⟨w, hnw, hav⟩ := convJoin h
  have ew : w = n := normalStarEq hn hnw
  cases ew
  obtain ⟨c, rfl, hbc⟩ := starAllInv hav
  exact ⟨c, rfl, starToConv hbc⟩

theorem viewBound
    (body : Term)
    (termBound : ∀ {d g a}, HasType d g body a →
      ∀ {n}, BetaNormal n → Conv a n →
        leadingLambdas body ≤ arrowSpine n)
    {d g n v} (hn : BetaNormal n) (h : Conv n v)
    (view : LambdaView d g body v) :
    leadingLambdas (.lam body) ≤ arrowSpine n := by
  induction view generalizing n with
  | arrow ka hbody =>
    obtain ⟨c, e, en, hca, heb⟩ := normalArrView hn h
    cases en
    cases hn with
    | arr hnc hne =>
      exact Nat.succ_le_succ (termBound hbody hne heb)
  | all inner ih =>
    obtain ⟨c, en, hbc⟩ := normalAllView hn h
    cases en
    cases hn with
    | all hnc =>
      exact ih termBound (n := c) hnc hbc.sym

/-! Bound a leading lambda prefix when the assigned type has a supplied normal form. -/
theorem leadingLambdaBound
    {d g m a} (h : HasType d g m a)
    {n} (hn : BetaNormal n) (ha : Conv a n) :
    leadingLambdas m ≤ arrowSpine n := by
  induction m generalizing d g a n with
  | var => exact Nat.zero_le _
  | app f u => exact Nat.zero_le _
  | lam body ih =>
    obtain ⟨v, hav, view⟩ := lambdaView h
    exact viewBound body
      (fun {d g a} hbody {n} hn hconv => ih hbody hn hconv)
      hn (ha.sym.trans hav) view

/-! Specialization to a supplied constructor-β-normal target type. -/
theorem leadingLambdaBoundAt
    {d g m a} (h : HasType d g m a) (hn : BetaNormal a) :
    leadingLambdas m ≤ arrowSpine a :=
  leadingLambdaBound h hn .refl

end Problem5.Work.Q020Spine
