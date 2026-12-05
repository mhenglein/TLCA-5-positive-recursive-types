import Problem5.Work.Q043LeastSet

namespace Problem5.Work.Q045ConflictOrder

open Q038SourceSemantics

variable {V : Type} {edges : V → Option (V × V)} {s producer : V → Prop}

/-- Only selected producers propagate constraints. An input step must also stay selected. -/
inductive SelectedPath (edges : V → Option (V × V)) (s producer : V → Prop) (goal : V) : V → Prop where
  | stop : SelectedPath edges s producer goal goal
  | output : producer i → s i → edges i = some (a,b) → s b →
      SelectedPath edges s producer goal b → SelectedPath edges s producer goal i
  | input : producer i → s i → edges i = some (a,b) → s a →
      SelectedPath edges s producer goal a → SelectedPath edges s producer goal i

def OnlyConflict (edges : V → Option (V × V)) (s producer : V → Prop) (r : V) :=
  ∀ {i a b}, producer i → s i → edges i = some (a,b) → s a → i = r

/-- A path to the sole possible input conflict first reaches it on output steps. -/
theorem outputPrefix (unique : OnlyConflict edges s producer r)
    (path : SelectedPath edges s producer r i) :
    ∃ n, Walk edges i (List.replicate n true) r := by
  induction path with
  | stop => exact ⟨0,.nil⟩
  | output _ _ edge _ _ ih =>
    obtain ⟨n,w⟩ := ih
    exact ⟨n+1,by simpa [List.replicate_succ] using Walk.output edge w⟩
  | input made yes edge inside _ _ =>
    obtain rfl := unique made yes edge inside
    exact ⟨0,.nil⟩

private theorem outputParity (n : Nat) : oddInputs (List.replicate n true) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, oddInputs] using ih

/-- With one conflicting producer input, that edge cannot belong to a selected cycle. -/
theorem noReturn (fits : Fits edges v) (unique : OnlyConflict edges s producer r)
    (edge : edges r = some (a,b)) : ¬ SelectedPath edges s producer r a := by
  intro path
  obtain ⟨n,w⟩ := outputPrefix unique path
  exact noOddCycle fits (.input edge w) (by simp [oddInputs, outputParity])

/-- Apply the restriction to a literal positive typing through a supported graph. -/
theorem sourceNoReturn (h : Positive.HasType g m t) {representative : V → Site m}
    (cert : Supported m representative edges)
    (unique : OnlyConflict edges s producer r) (edge : edges r = some (a,b)) :
    ¬ SelectedPath edges s producer r a := by
  obtain ⟨sites,_,laws⟩ := rawAssignment (sourceEquations h (fun _ _ => False))
  exact noReturn (cert _ sites laws) unique edge

end Problem5.Work.Q045ConflictOrder
