import Problem5.Work.Q109Separation

/-! A closed, pure lambda-term answering TLCA Problem 5 affirmatively. -/
namespace Problem5.Solution

abbrev witness := Work.Q109Witness.witness

/-- The displayed term has positive type o → R → R with R = μX.o → X. -/
theorem positive : Positive.HasType [] witness (.arr Work.Q055PushPeel.atom Work.Q055PushPeel.step) :=
  Work.Q109Witness.source

/-- No Curry-style Fω judgment types the same term, in any well-formed context. -/
theorem noOmega : ¬ Omega.Typable witness :=
  fun h => Work.Q109Separation.heldUntypable (Work.Q109Witness.sameTypability.mp h)

/-- With finite well-formed named contexts, no published-style assignment
derives any result for the independently written named witness. -/
theorem noNamedAssignment {Δ g t} (good : ∀ p ∈ g, Work.Q006NormalAssignment.Kinding Δ p.2 .star) :
    ¬ Work.Q006NormalAssignment.Assign Δ g Work.Q109Witness.named t := by
  intro h
  have ht := Work.Q006NormalAssignment.typableCode h good
  rw [Work.Q109Witness.namedCode] at ht
  exact noOmega ht

/-- The existential proposition from the project's original target file. -/
theorem separation : Target.Separation :=
  ⟨witness,⟨[],_,by simp,positive⟩,noOmega⟩

theorem noInclusion : ¬ Target.Inclusion := Target.incompatible separation

end Problem5.Solution
