import Problem5.Work.Q045ConflictOrder

namespace Problem5.Work.Q062LowLabels

open Q038SourceSemantics Q043ConsumerSets Q045ConflictOrder

/-- All output edges count, whether or not the class also has a producer. -/
inductive Outputs (edges : V → Option (V × V)) : V → V → Prop where
  | refl : Outputs edges i i
  | next : edges i = some (a,b) → Outputs edges b j → Outputs edges i j

theorem Outputs.snoc (path : Outputs edges i j) (h : edges j = some (a,b)) : Outputs edges i b := by
  induction path with
  | refl => exact .next h .refl
  | next e _ ih => exact .next e (ih h)

private theorem evenOutput (h : Outputs edges i j) :
    ∃ bits, Walk edges i bits j ∧ oddInputs bits = false := by
  induction h with
  | refl => exact ⟨[],.nil,rfl⟩
  | next e _ ih => obtain ⟨w,walk,even⟩ := ih; exact ⟨true::w,.output e walk,even⟩

theorem noOutputReturn (fits : Fits edges vals) (hit : edges r = some (a,b)) :
    ¬ Outputs edges a r := by
  intro low
  obtain ⟨_,w,even⟩ := evenOutput low
  exact noOddCycle fits (.input hit w) (by simp [oddInputs,even])

/-- This uses incidence in the original term, allowing repeated annotations at the one conflict. -/
inductive Layered {V : Type} (selected low : V → Prop) : List V → Term → V → Prop where
  | var : g[i]? = some a → Layered selected low g (.var i) a
  | lam : (selected c → selected b) → (low c → low b) →
      (selected c → selected a → ¬low c ∧ low a) → Layered selected low (a::g) m b →
      Layered selected low g (.lam m) c
  | app : selected c → (low c → low b) → Layered selected low g f c →
      Layered selected low g u a → Layered selected low g (.app f u) b

theorem partition (term : Incidence edges prod use g m t) (fits : Fits edges vals)
    (only : OnlyConflict edges (Required edges prod use) prod r) (edge : edges r = some (a,b)) :
    Layered (Required edges prod use) (Outputs edges a) g m t := by
  induction term with
  | var hit => exact .var hit
  | lam made hit _ ih =>
    apply Layered.lam (fun yes => .body yes made hit) (fun low => low.snoc hit) _ ih
    intro head input
    obtain rfl := only made head hit input
    rw [edge] at hit
    cases hit
    exact ⟨noOutputReturn fits edge,.refl⟩
  | app used edge _ _ f u => exact .app (.used used) (fun low => low.snoc edge) f u

theorem positivePartition {V : Type} {edges : V → Option (V × V)} {prod use : V → Prop}
    {g : List V} {m : Term} {t r a b : V} (term : Incidence edges prod use g m t) (h : Positive.HasType ctx m ty)
    {repr : V → Site m} (supports : Supported m repr edges)
    (only : OnlyConflict edges (Required edges prod use) prod r) (edge : edges r = some (a,b)) :
    Layered (Required edges prod use) (Outputs edges a) g m t := by
  obtain ⟨sites,_,laws⟩ := rawAssignment (sourceEquations h (fun _ _ => False))
  exact partition term (supports _ sites laws) only edge

end Problem5.Work.Q062LowLabels
