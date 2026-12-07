import Problem5.Paper
import Problem5.Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Problem5

/-- Read the conclusion without the project's shorthand for separation. -/
example : ∃ m : Term, Positive.Typable m ∧ ¬ Omega.Typable m := Paper.separation

/-- Check that the named expression in the paper is exactly the original witness. -/
example (env : List Nat) : Paper.displayed.code env = Solution.witness := rfl

/-- A second transcription uses only the raw variable, lambda and application
constructors. Under the client binder the environment is [f, x, a]. -/
example :
    let push : Term := .lam (.lam (.var 1))
    let peel : Term := .lam (.app (.var 0) (.var 3))
    let inner : Term := .app (.var 2) (.app (.var 2) (.var 1))
    let callback : Term := .lam (.lam (.app (.var 1) (.lam inner)))
    let client : Term := .lam (.app (.app (.var 0) peel) (.app (.app (.var 0) push) (.var 1)))
    Paper.witness = .lam (.lam (.app client callback)) := rfl

open Lean Elab Command in
run_cmd
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let spineAxioms := [``propext, ``Quot.sound]
  let checks : List (Name × List Name) := [
    (``Paper.displayedCode, []), (``Paper.size, []),
    (``Paper.closed, [``propext, ``Classical.choice]),
    (``Paper.positiveTyping, [``propext]), (``Paper.namedPositive, [``propext]),
    (``Paper.sharedDeclaration, standard), (``Paper.unequalGaps, spineAxioms),
    (``Work.Q109EndpointBounds.pushMinimum, spineAxioms),
    (``Work.Q109EndpointBounds.peelHeight, spineAxioms),
    (``Work.Q109TelescopeObstruction.excludeOpened, spineAxioms),
    (``Paper.noOmega, standard), (``Paper.noNamedAssignment, standard),
    (``Paper.separation, standard), (``Solution.separation, standard)]
  for (decl, expected) in checks do
    let actual ← collectAxioms decl
    unless actual.size == expected.length && expected.all (actual.contains ·) do
      throwError "{decl}: expected axioms {expected}, found {actual}"
  logInfo m!"Checked the statements and exact axiom sets of {checks.length} declarations."

#check Problem5.Paper.separation
#print axioms Problem5.Paper.separation
#print axioms Problem5.Paper.noNamedAssignment
