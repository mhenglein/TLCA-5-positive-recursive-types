import Problem5.Work.Q038SourceSemantics

namespace Problem5.Work.Q110NegativeEleven

open Problem5
open Positive
open Q038SourceSemantics

private inductive CycleVertex where
  | a | b | d | e
  deriving DecidableEq

private def cycleEdges : CycleVertex → Option (CycleVertex × CycleVertex)
  | .a => some (.b, .d)
  | .b => some (.e, .a)
  | .d | .e => none

theorem noOddCycleTwo {a b d e : Value}
    (ha : a = arrow b d) (hb : b = arrow e a) : False := by
  let values : CycleVertex → Value
    | .a => a
    | .b => b
    | .d => d
    | .e => e
  have fits : Fits cycleEdges values := by
    intro i l r edge
    cases i with
    | a => cases edge; exact ha
    | b => cases edge; exact hb
    | d => simp [cycleEdges] at edge
    | e => simp [cycleEdges] at edge
  have walk : Walk cycleEdges .a [false, true] .a :=
    .input (by rfl) (.output (by rfl) .nil)
  exact noOddCycle fits walk (by decide)

def negativeCases : List Term := [
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.app (.var 0) (.var 1)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.app (.var 1) (.var 0)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 2))))
    (.lam (.app (.var 1) (.var 0)))),
  .lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0))))
    (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0))
    (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0))
    (.lam (.var 1))),
  .app (.lam (.app (.var 0) (.lam (.var 0))))
    (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.lam (.lam (.lam (.var 3))))),
  .app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.lam (.app (.var 0) (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.lam (.app (.var 1) (.var 0)))),
  .app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.app (.var 0) (.lam (.var 0)))),
  .app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.app (.lam (.var 0)) (.var 0))),
  .app (.lam (.app (.var 0) (.lam (.var 1))))
    (.lam (.app (.lam (.var 1)) (.var 0))),
  .app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1)))))
    (.lam (.var 0))
]

private theorem excludedTwo : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.app (.var 0) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.lam (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.app (.var 0) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x, y, root, ⟨p, ⟨x₁, y₁, eq₁, ⟨p₁, loc₁, ⟨x₂, y₂, eq₂, loc₂⟩⟩⟩,
    ⟨x₃, y₃, eq₃, ⟨p₂, loc₃, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedThree : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.lam (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x, y, root, ⟨p, ⟨x₁, y₁, eq₁, ⟨p₁, loc₁, ⟨x₂, y₂, eq₂, loc₂⟩⟩⟩,
    ⟨x₃, y₃, eq₃, ⟨p₂, loc₃, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedFive : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 2))))
      (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.lam (.app (.lam (.app (.var 0) (.lam (.var 2))))
        (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x, y, root, ⟨p, ⟨x₁, y₁, eq₁, ⟨p₁, loc₁, ⟨x₂, y₂, eq₂, loc₂⟩⟩⟩,
    ⟨x₃, y₃, eq₃, ⟨p₂, loc₃, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedNine : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0))))
      (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0))))
        (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x, y, root, ⟨p, ⟨p₁, ⟨x₁, y₁, eq₁, loc₁⟩,
    ⟨x₂, y₂, eq₂, loc₂, loc₃⟩⟩, ⟨x₃, y₃, eq₃, loc₄⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedFifteen : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0))
      (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0))
        (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x, y, root, ⟨p, ⟨p₁, ⟨x₁, y₁, eq₁,
    ⟨x₂, y₂, eq₂, ⟨p₂, loc₁, loc₂⟩⟩⟩, loc₃⟩,
    ⟨x₃, y₃, eq₃, loc₄⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedSeventeen : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0))
      (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0))
        (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x, y, root, ⟨p, ⟨p₁, ⟨x₁, y₁, eq₁,
    ⟨x₂, y₂, eq₂, ⟨p₂, loc₁, loc₂⟩⟩⟩, loc₃⟩,
    ⟨x₃, y₃, eq₃, loc₄⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedTwentyTwo : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 0))))
      (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 0))))
        (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨q₂, loc₃, ⟨x₃, y₃, eq₄, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedTwentyFive : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.lam (.lam (.lam (.var 3)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.lam (.lam (.lam (.var 3)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨x₃, y₃, eq₄, ⟨x₄, y₄, eq₅, ⟨x₅, y₅, eq₆, loc₃⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedTwentySix : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.lam (.app (.var 0) (.var 1)))) ) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.lam (.app (.var 0) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨x₃, y₃, eq₄, ⟨q₂, loc₃, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedTwentySeven : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨x₃, y₃, eq₄, ⟨q₂, loc₃, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedTwentyEight : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.app (.var 0) (.lam (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.app (.var 0) (.lam (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨q₂, loc₃, ⟨x₃, y₃, eq₄, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedTwentyNine : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨q₂, loc₃, ⟨x₃, y₃, eq₄, loc₄⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedThirty : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.app (.lam (.var 0)) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.app (.lam (.var 0)) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨q₂, ⟨x₃, y₃, eq₄, loc₃⟩, loc₄⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedThirtyOne : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1))))
      (.lam (.app (.lam (.var 1)) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.lam (.app (.var 0) (.lam (.var 1))))
        (.lam (.app (.lam (.var 1)) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨x, y, eq₁, ⟨q, loc₁, ⟨x₁, y₁, eq₂, loc₂⟩⟩⟩,
    ⟨x₂, y₂, eq₃, ⟨q₂, ⟨x₃, y₃, eq₄, loc₃⟩, loc₄⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

private theorem excludedThirtySix : ¬ Positive.Typable
    (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1)))))
      (.lam (.var 0))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
      (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1)))))
        (.lam (.var 0))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p, ⟨q, ⟨x, y, eq₁, loc₁⟩,
    ⟨x₂, y₂, eq₂, ⟨q₂, loc₂, ⟨x₃, y₃, eq₃, loc₃⟩⟩⟩⟩,
    ⟨x₄, y₄, eq₄, loc₄⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc₁ loc₂ loc₃ loc₄
  grind only [arrowInj, noOddCycleTwo]

theorem excluded {m : Term} (mem : m ∈ negativeCases) : ¬ Positive.Typable m := by
  simp only [negativeCases, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excludedTwo
  · exact excludedThree
  · exact excludedFive
  · exact excludedNine
  · exact excludedFifteen
  · exact excludedSeventeen
  · exact excludedTwentyTwo
  · exact excludedTwentyFive
  · exact excludedTwentySix
  · exact excludedTwentySeven
  · exact excludedTwentyEight
  · exact excludedTwentyNine
  · exact excludedThirty
  · exact excludedThirtyOne
  · exact excludedThirtySix

end Problem5.Work.Q110NegativeEleven
