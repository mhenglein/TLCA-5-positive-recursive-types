import Problem5.Work.Q105FiniteWalks
import Problem5.Work.Q105GraphObstruction

namespace Problem5.Work.Q105FiniteClassification

open Q105GraphFamilies Q105FiniteWalks

/-- No finiteness is needed for the two bounds on walks. Vertex kinds may
    have arbitrary finite order and each edge may choose its own index map. -/
theorem realizableIffBounds (edge : V → Op → V → Prop) :
    Realizable edge ↔ ∀ i, (∃ h, Future edge i h) ∨ ∃ h, Past edge i h :=
  ⟨Q105GraphObstruction.realizableBounds edge,realizableOfBounds edge⟩

/-- For finite graphs the exact obstruction is a directed walk from a
    positive closed walk to a negative closed walk, including a walk of length zero. -/
theorem finiteRealizableIff (edge : V → Op → V → Prop)
    (vertices : List V) (covers : ∀ i, i ∈ vertices) :
    Realizable edge ↔ ¬ OppositeCycles edge :=
  (realizableIffBounds edge).trans (finiteCriterion edge vertices covers)

/-- The smallest directed obstruction also rules out arbitrary, higher-kinded
    candidate families on an infinite ambient vertex set. -/
theorem pushCannotReachPeel (push : edge i .push i) (path : Walk edge i j r)
    (peel : edge j .peel j) : ¬ Realizable edge := fun candidate =>
  noCyclesOfBounds ((realizableIffBounds _).mp candidate) (orderedLoops push path peel)

end Problem5.Work.Q105FiniteClassification
