import Problem5.Work.Q012

namespace Problem5.Work.MixedApplications

open Positive
open Q002 (UnfoldOnly)
open Q012 (FoldOnly)

/-- Above the first application, either recursive rule is allowed. Within its
    premises, one of the two recursive rules may be used arbitrarily. -/
inductive OneDirectionBelow : List Ty → Term → Ty → Prop where
  | onlyFolds : FoldOnly g m a → OneDirectionBelow g m a
  | onlyUnfolds : UnfoldOnly g m a → OneDirectionBelow g m a
  | lam : valid a = true → OneDirectionBelow (a :: g) m b → OneDirectionBelow g (.lam m) (.arr a b)
  | fold : valid (.mu b) = true → OneDirectionBelow g m (unfoldBody b) → OneDirectionBelow g m (.mu b)
  | unfold : OneDirectionBelow g m (.mu b) → OneDirectionBelow g m (unfoldBody b)

/-- Discard outer recursive conversions, rebuilding abstractions at the
    recovered result type. This retains the entire term and its source context. -/
theorem recover (h : OneDirectionBelow g m a) :
    ∃ b, FoldOnly g m b ∨ UnfoldOnly g m b := by
  induction h with
  | onlyFolds core => exact ⟨_, Or.inl core⟩
  | onlyUnfolds core => exact ⟨_, Or.inr core⟩
  | lam ok _ ih =>
    obtain ⟨_, core | core⟩ := ih
    · exact ⟨_, Or.inl (.lam ok core)⟩
    · exact ⟨_, Or.inr (.lam ok core)⟩
  | fold _ _ ih => exact ih
  | unfold _ ih => exact ih

theorem sameTerm (h : OneDirectionBelow g m a) : Omega.Typable m := by
  obtain ⟨_, core | core⟩ := recover h
  · exact Q012.foldOnlyTypable core
  · exact Q002.unfoldOnlyTypable core

end Problem5.Work.MixedApplications
