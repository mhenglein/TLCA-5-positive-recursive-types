import Problem5.Work.Q015Reduction

namespace Problem5.Work.Q052KDomain

open Problem5 Omega
open Q006Confluence Q015Reduction

/-! The first projection has an exact two-lambda generation interface. -/

/-- Every arrow typing of K exposes the first lambda domain and a typing of
    the remaining literal lambda. This is independent of constructor rank. -/
theorem arrowView (h : HasType d [] Term.kestrel (.arr a b)) :
    ∃ p q, HasKind d p .star ∧ Conv a p ∧
      HasType d [p] (.lam (.var 1)) q ∧ Conv b q := by
  obtain ⟨v, eq, outer⟩ := lambdaView h
  cases outer with
  | all inner => exact False.elim (arrNotAll eq)
  | arrow kp body =>
      obtain ⟨left, right⟩ := arrInjective eq
      exact ⟨_, _, kp, left, body, right⟩

/-- Conversely, an exposed first lambda and a second-lambda typing reconstruct
    the corresponding K arrow after constructor conversion. -/
theorem arrowIntro (ha : HasKind d a .star) (hbody : HasType d [a]
    (.lam (.var 1)) b) (eq : Conv b c) (hc : HasKind d c .star) :
    HasType d [] Term.kestrel (.arr a c) :=
  .conv (.lam ha hbody) (.arr .refl eq) (.arr ha hc)

/-- The closed K admits its ordinary polymorphic principal scheme. -/
theorem polymorphic :
    HasType [] [] Term.kestrel
      (.all .star (.all .star
        (.arr (.var 1) (.arr (.var 0) (.var 1))))) := by
  exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))

end Problem5.Work.Q052KDomain
