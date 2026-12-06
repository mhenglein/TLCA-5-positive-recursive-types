import Problem5.Work.Q038SourceSemantics

namespace Problem5.Work.Q101WitnessAlias

open Positive
open Q038SourceSemantics
open Q013

/-!
The tempting way to identify the two copies of `Term.two` in 22K is
`(λq. q q) Term.two`.  It does contract to the original application, but the
same source variable is then both the function and its argument.  The source
equations force its value to be `arrow` of itself, so this alias is not a
positive source term.  This is a local obstruction, not a claim about all
beta-expansions.
-/

def selfAlias : Term :=
  .app (.app (.lam (.app (.var 0) (.var 0))) Term.two) Term.kestrel

theorem selfAliasReduces : Beta selfAlias Term.twoTwoK := by
  change Beta
    (.app (.app (.lam (.app (.var 0) (.var 0))) Term.two) Term.kestrel)
    (.app (.app Term.two Term.two) Term.kestrel)
  exact .left .root

theorem selfApplicationRedexExcluded :
    ¬ HasType g (.app (.lam (.app (.var 0) (.var 0))) u) t := by
  intro h
  let e : Env := fun _ _ => False
  have equations := sourceEquations h e
  change Equations (g.map (fun t => denote t e))
      (.app (.lam (.app (.var 0) (.var 0))) u) _ at equations
  simp only [Equations] at equations
  grind only [→ arrowInj, → noInputLoop]

theorem selfAliasExcluded : ¬ HasType [] selfAlias a := by
  intro h
  have equations := sourceEquations h (fun _ _ => False)
  change Equations []
      (.app (.app (.lam (.app (.var 0) (.var 0))) Term.two) Term.kestrel) _ at equations
  simp only [Equations] at equations
  grind only [→ arrowInj, → noInputLoop]

end Problem5.Work.Q101WitnessAlias
