import Problem5.Work.Q120Pair
import Problem5.Work.Q006NormalAssignment
import Problem5.Work.Q007

namespace Problem5.Work.Q120Named
open Q006NormalAssignment (Subject Kinding Assign typableCode)
open Q007.Named

/-- Names 0, 1, 2, 3, 4 denote a, x, g, y, z respectively. -/
def callback : Subject :=
  .lam 2 (.lam 3 (.app (.var 2) (.app (.var 3) (.app (.var 2) (.lam 4 (.var 3))))))
def first : Subject :=
  .lam 0 (.app (.lam 1 (.app (.var 1) (.app (.var 1) (.var 0)))) callback)
def second : Subject :=
  .app (.lam 1 (.lam 0 (.app (.var 1) (.app (.var 1) (.var 0))))) callback

theorem codes (env : List Nat) :
    first.code env = Q110Minimum.witness ∧ second.code env = Q120Pair.second := ⟨rfl,rfl⟩

abbrev o : Ty := .var 0
abbrev stream : Ty := .arr o (.var 1)
abbrev R : Ty := .mu 1 stream
abbrev H : Ty := .arr R o

/-- The only substitution is into o → X, which contains no binder. -/
theorem unfoldStream : NamedSubst.unfold 1 stream = .arr o R := rfl

private theorem argument (g : List Ty) :
    HasType [0] g (callback.code []) (.arr H H) := by
  apply HasType.lam rfl
  apply HasType.lam rfl
  apply HasType.app (a := R) (.var rfl rfl)
  apply HasType.app (a := o)
  · exact .unfold (name := 1) (body := stream) (.var rfl rfl)
  · apply HasType.app (a := R) (.var rfl rfl)
    exact .fold (name := 1) (body := stream) rfl (.lam rfl (.var rfl rfl))

theorem positive :
    HasType [0] [] (first.code []) (.arr H H) ∧
    HasType [0] [] (second.code []) (.arr H H) := by
  constructor
  · apply HasType.lam rfl
    apply HasType.app (a := .arr H H) _ (argument _)
    apply HasType.lam rfl
    exact .app (a := H) (.var rfl rfl) (.app (a := H) (.var rfl rfl) (.var rfl rfl))
  · apply HasType.app (a := .arr H H) _ (argument _)
    apply HasType.lam rfl
    apply HasType.lam rfl
    exact .app (a := H) (.var rfl rfl) (.app (a := H) (.var rfl rfl) (.var rfl rfl))

theorem noAssignment {Δ g t} (good : ∀ p ∈ g, Kinding Δ p.2 .star) :
    ¬ Assign Δ g first t ∧ ¬ Assign Δ g second t := by
  constructor
  · intro h
    have ht := typableCode h good
    rw [(codes _).1] at ht
    exact Q110Minimum.noOmega ht
  · intro h
    have ht := typableCode h good
    rw [(codes _).2] at ht
    exact Q120Pair.noOmega ht

end Problem5.Work.Q120Named
