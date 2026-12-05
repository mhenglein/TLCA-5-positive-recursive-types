import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q046CofinalSpines

open Omega
open Q043ConsumerSets
open Q042SingleConsumer (spine)

def demand : Term → Nat
  | .var _ => 0
  | .lam b => demand b + 1
  | .app f _ => demand f - 1

theorem selectedNeedsSelectedContext (h : Colored S g m a) (selected : S a)
    (unselected : ∀ v, v ∈ g → ¬ S v) : False := by
  revert selected unselected
  induction h with
  | var loc =>
    intro selected unselected
    exact (unselected _ (List.mem_of_getElem? loc)) selected
  | @lam c a b g m rule body ih =>
    intro selected unselected
    obtain ⟨outside, inside⟩ := rule selected
    apply ih inside
    intro v found
    simp only [List.mem_cons] at found
    cases found with
    | inl equal => exact equal ▸ outside
    | inr tail => exact unselected v tail
  | @app c g f u a b yes hf hu ihf ihu =>
    intro selected unselected
    exact ihf yes unselected

theorem selectedImpossibleEmpty (h : Colored S [] m a) (selected : S a) : False := by
  exact selectedNeedsSelectedContext h selected (by simp)

def projection : Term := .lam (.var 1)

theorem projectionAt (n : Nat) :
    HasType [] [spine 0] projection (spine (n + 1)) := by
  have typed : SystemF [] [spine 0] projection (spine (n + 1)) := by
    simpa [projection, spine, instantiate, Ty.subst] using
      (SystemF.gen
        (SystemF.lam (.var rfl)
          (SystemF.inst
            (SystemF.var (by rfl) (pureSpine (d := [.star]) 0))
            (pureSpine (d := [.star]) n))))
  exact embed typed

theorem projectionNotAtZero : ¬HasType [] [spine 0] projection (spine 0) := by
  intro typed
  have normal : Q020Spine.BetaNormal (spine 0) := by
    change Q020Spine.BetaNormal (.all .star (.var 0))
    exact .all .var
  have bound := Q020Spine.leadingLambdaBoundAt typed normal
  change 1 ≤ 0 at bound
  omega

theorem selectedAtDemand (h : Colored S g m a) (selected : S a)
    (ctx : Inputs S d g e) :
    ∀ n, demand m ≤ n → SystemF d e m (spine n) := by
  induction h generalizing d e with
  | var loc =>
    intro n _
    obtain ⟨t, found, p, ok⟩ := ctx _ _ loc
    have raw := SystemF.var found p
    exact .inst (by simpa [spine, ok selected] using raw) (pureSpine n)
  | @lam c a b g m rule body ih =>
    intro n large
    obtain ⟨outside, inside⟩ := rule selected
    simp [demand] at large
    cases n with
    | zero => omega
    | succ k =>
      have lower : demand m ≤ k := by omega
      have input := extendInputs (liftInputs ctx) (t := .var 0) (.var rfl)
        (fun bad => False.elim (outside bad))
      simpa [spine] using
        (SystemF.gen (SystemF.lam (.var rfl) (ih inside input k lower)))
  | @app c g f u a b yes hf hu ihf ihu =>
    intro n large
    have headLower : demand f ≤ n + 1 := by
      simp [demand] at large
      omega
    have fn := ihf yes ctx (n + 1) headLower
    obtain ⟨_, argType, arg, _⟩ := synthesize hu ctx
    simpa using (consume fn arg argType)

/-- A selected result has every sufficiently large finite universal spine type.
The threshold is constructive but intentionally not claimed minimal. -/
theorem synthesizeCofinal (h : Colored S g m a) (ctx : Inputs S d g e) :
    ∃ t, Proper d t ∧ SystemF d e m t ∧
      (S a → ∃ N, ∀ n, N ≤ n → SystemF d e m (spine n)) := by
  induction h generalizing d e with
  | var loc =>
    obtain ⟨t, found, p, ok⟩ := ctx _ _ loc
    refine ⟨t, p, .var found p, ?_⟩
    intro selected
    refine ⟨0, ?_⟩
    intro n _
    have raw := SystemF.var found p
    exact .inst (by simpa [spine, ok selected] using raw) (pureSpine n)
  | @lam c a b _ _ rule _ ih =>
    by_cases selected : S c
    · obtain ⟨outside, inside⟩ := rule selected
      have input := extendInputs (liftInputs ctx) (t := .var 0) (.var rfl)
        (fun bad => False.elim (outside bad))
      obtain ⟨_, _, body, cofinal⟩ := ih input
      obtain ⟨N, bodyAll⟩ := cofinal inside
      refine ⟨spine (N + 1), pureSpine _, ?_, ?_⟩
      · simpa [spine] using
          (SystemF.gen (SystemF.lam (.var rfl) (bodyAll N (Nat.le_refl N))))
      · intro _
        refine ⟨N + 1, ?_⟩
        intro n large
        cases n with
        | zero => omega
        | succ k =>
          have lower : N ≤ k := by omega
          simpa [spine] using
            (SystemF.gen (SystemF.lam (.var rfl) (bodyAll k lower)))
    · obtain ⟨t, p, body, _⟩ := ih
        (extendInputs ctx (pureSpine 0) (fun _ => rfl))
      refine ⟨.arr (spine 0) t, .arr (pureSpine 0) p, SystemF.lam (pureSpine 0) body, ?_⟩
      intro bad
      exact False.elim (selected bad)
  | app yes _ _ ihf ihu =>
    obtain ⟨_, _, fn, fnCofinal⟩ := ihf ctx
    obtain ⟨N, fnAll⟩ := fnCofinal yes
    obtain ⟨_, argType, arg, _⟩ := ihu ctx
    have fnBase := fnAll N (Nat.le_refl N)
    have wholeBase := consume fnBase arg argType
    refine ⟨spine (N - 1), pureSpine _, wholeBase, ?_⟩
    intro _
    refine ⟨N, ?_⟩
    intro n large
    have fnAt := fnAll (n + 1) (by omega)
    simpa using (consume fnAt arg argType)

theorem selectedCofinal (h : Colored S g m a) (selected : S a)
    (ctx : Inputs S d g e) :
    ∃ N, ∀ n, N ≤ n → SystemF d e m (spine n) := by
  exact ⟨demand m, selectedAtDemand h selected ctx⟩

theorem finiteCofinal {ι : Type} (xs : List ι) (P : ι → Nat → Prop)
    (cofinal : ∀ i, i ∈ xs → ∃ N, ∀ n, N ≤ n → P i n) :
    ∃ N, ∀ n, N ≤ n → ∀ i, i ∈ xs → P i n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨nx, hx⟩ := cofinal x (by simp)
    obtain ⟨nt, ht⟩ := ih (fun i hi => cofinal i (by simp [hi]))
    refine ⟨max nx nt, ?_⟩
    intro n lower i hi
    simp only [List.mem_cons] at hi
    cases hi with
    | inl equal =>
      subst x
      exact hx n (by omega)
    | inr tail =>
      exact ht n (by omega) i tail

theorem finiteCommonRung {ι : Type} (xs : List ι) (P : ι → Nat → Prop)
    (cofinal : ∀ i, i ∈ xs → ∃ N, ∀ n, N ≤ n → P i n) :
    ∃ N, ∀ i, i ∈ xs → P i N := by
  obtain ⟨N, all⟩ := finiteCofinal xs P cofinal
  exact ⟨N, fun i hi => all N (Nat.le_refl N) i hi⟩

structure SelectedTerm {V : Type} (S : V → Prop) (g : List V) where
  term : Term
  label : V
  colored : Colored S g term label
  selected : S label

theorem commonSelectedRung {V : Type} {S : V → Prop} {d : List Kind}
    {g : List V} {e : List Ty} (ctx : Inputs S d g e)
    (xs : List (SelectedTerm S g)) :
    ∃ N, ∀ q, q ∈ xs → SystemF d e q.term (spine N) := by
  apply finiteCommonRung xs (fun q n => SystemF d e q.term (spine n))
  intro q hq
  exact selectedCofinal q.colored q.selected ctx

structure SelectedWitness {V : Type} (S : V → Prop) where
  d : List Kind
  g : List V
  e : List Ty
  term : Term
  label : V
  colored : Colored S g term label
  context : Inputs S d g e
  selected : S label

theorem commonWitnessRung {V : Type} {S : V → Prop}
    (xs : List (SelectedWitness S)) :
    ∃ N, ∀ q, q ∈ xs → SystemF q.d q.e q.term (spine N) := by
  apply finiteCommonRung xs (fun q n => SystemF q.d q.e q.term (spine n))
  intro q hq
  exact selectedCofinal q.colored q.selected q.context

theorem selectedDeclarationCanBeReused
    (found : e[i]? = some (spine 0)) :
    ∀ {a}, Proper d a → SystemF d e (.var i) a := by
  intro a p
  exact .inst (by simpa [spine] using (SystemF.var found (pureSpine (d := d) 0))) p

end Problem5.Work.Q046CofinalSpines
