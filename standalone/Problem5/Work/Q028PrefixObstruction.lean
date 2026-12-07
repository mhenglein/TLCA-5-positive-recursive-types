import Problem5.Work.Q023Normalization
import Problem5.Work.Q016Identity

namespace Problem5.Work.Q028PrefixObstruction

open Omega Q001Basis Q013 Q020Spine

/-- A single bound covers all finite reducts at the original context and type. -/
theorem reductBound (h : HasType d g m a) (good : Q015Reduction.Good d g) :
    ∃ b, ∀ v, Steps m v → leadingLambdas v ≤ b := by
  obtain ⟨b, bound⟩ := Q023Normalization.uniformLeadingLambdaBound (Q012.resultKind h)
  refine ⟨b, fun v red => bound (g := g) ?_⟩
  induction red with
  | refl => exact h
  | next step _ ih => exact ih (Q015Reduction.subjectReduction h good step)

/-- A different reduct may supply each requested prefix. -/
theorem untypableOfUnbounded (unbounded : ∀ b, ∃ v, Steps m v ∧ b < leadingLambdas v) :
    ¬ Typable m := by
  rintro ⟨_, _, _, wf, h⟩
  obtain ⟨b, bound⟩ := reductBound h (fun _ _ atI => wf _ (List.mem_of_getElem? atI))
  obtain ⟨v, red, lt⟩ := unbounded b
  exact (Nat.not_lt_of_ge (bound v red)) lt

def pair := Term.app witness witness

theorem pairPrefix (n : Nat) : Steps pair (Q016Identity.nest n pair) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have grow : Beta pair (.lam pair) := Beta.root
    exact .next grow (lamSteps ih)

private theorem prefixLength (n : Nat) : leadingLambdas (Q016Identity.nest n pair) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem pairUntypable : ¬ Typable pair := by
  apply untypableOfUnbounded
  intro b
  exact ⟨_, pairPrefix (b+1), by rw [prefixLength]; omega⟩

theorem tripleToPair : Steps (.app Q005.triple witness) pair :=
  .next Beta.root (.next (.left (Beta.root (a := witness))) (.next Beta.root .refl))

theorem tripleWitnessUntypable : ¬ Typable (.app Q005.triple witness) :=
  fun h => pairUntypable (stepsKeep Q015Reduction.typableSubjectReduction tripleToPair h)

/-- Any type of W is excluded as an input to D, at all finite kinds. -/
theorem rejectsWitnessDomain (hw : HasType d g witness a) :
    ¬ HasType d g Q005.triple (.arr a b) := by
  intro hd
  have closed : InScope 0 (.app Q005.triple witness) := by simp [InScope, Q005.triple, witness]
  exact tripleWitnessUntypable ⟨d, [], b, by simp,
    restrictTerm (.app hd hw) closed (by omega)⟩

theorem sharedDomainControls :
    (¬ HasType d g Q005.triple (.arr Q005.otherShared b)) ∧
    (¬ HasType d g Q005.triple (.arr Q013.family b)) :=
  ⟨rejectsWitnessDomain witnessType, rejectsWitnessDomain familyTypings.1⟩

end Problem5.Work.Q028PrefixObstruction
