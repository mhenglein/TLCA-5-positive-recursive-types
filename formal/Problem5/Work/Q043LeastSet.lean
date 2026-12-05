import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q043LeastSet

variable {V : Type}

/-- Producing r binds a variable at d and returns a body at b. -/
structure Admissible (calls : V → Prop) (produces : V → V → V → Prop) (s : V → Prop) : Prop where
  call : ∀ {v}, calls v → s v
  lambda : ∀ {r d b}, produces r d b → s r → ¬s d ∧ s b

inductive Needed (calls : V → Prop) (produces : V → V → V → Prop) : V → Prop where
  | call : calls v → Needed calls produces v
  | result : Needed calls produces r → produces r d b → Needed calls produces b

theorem least (ok : Admissible calls produces s) (h : Needed calls produces v) : s v := by
  induction h with
  | call used => exact ok.call used
  | result _ hl prior => exact (ok.lambda hl prior).2

/-- The output closure is least, even for infinite sets of labels. -/
theorem feasibleIff :
    (∃ s : V → Prop, Admissible calls produces s) ↔
    ∀ {r d b}, produces r d b → Needed calls produces r → ¬Needed calls produces d := by
  constructor
  · rintro ⟨s,ok⟩ r d b lam hr hd
    exact (ok.lambda lam (least ok hr)).1 (least ok hd)
  · intro disjoint
    exact ⟨Needed calls produces, ⟨Needed.call,fun h hr => ⟨disjoint h hr,.result hr h⟩⟩⟩

def Produces (edges : V → Option (V × V)) (producer : V → Prop) (r d b : V) :=
  producer r ∧ edges r = some (d,b)

/-- The relational closure agrees with the arrow graph construction. -/
theorem neededIffRequired :
    Needed calls (Produces edges producer) v ↔ Q043ConsumerSets.Required edges producer calls v := by
  constructor
  · intro h
    induction h with
    | call used => exact .used used
    | result _ prod ih => exact .body ih prod.1 prod.2
  · intro h
    induction h with
    | used called => exact .call called
    | body _ made edge ih => exact .result ih ⟨made,edge⟩

theorem graphSystemFOfNoConflict (term : Q043ConsumerSets.Incidence edges producer calls g m a)
    (disjoint : ∀ {r d b}, Produces edges producer r d b →
      Needed calls (Produces edges producer) r → ¬Needed calls (Produces edges producer) d) :
    ∃ t, Q043ConsumerSets.Proper [] t ∧
      Q043ConsumerSets.SystemF [] (g.map (fun _ => Q042SingleConsumer.spine 0)) m t := by
  have safe v a b made selected edge input :=
    disjoint (show Produces edges producer v a b from ⟨made, edge⟩)
      (neededIffRequired.mpr selected) (neededIffRequired.mpr input)
  obtain ⟨s, ok⟩ := (Q043ConsumerSets.admissibleIff edges producer calls).mpr safe
  exact Q043ConsumerSets.graphSystemF term ok

end Problem5.Work.Q043LeastSet
