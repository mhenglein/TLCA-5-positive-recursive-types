import Problem5.Work.Q110NegativeEleven

namespace Problem5.Work.Q112NegativeTwelve

open Problem5
open Positive
open Q038SourceSemantics
open Q110NegativeEleven

private inductive CycleVertexFour where
  | a | b | d | e
  deriving DecidableEq

private def cycleEdgesTwoOutput : CycleVertexFour → Option (CycleVertexFour × CycleVertexFour)
  | .a => some (.d, .b)
  | .b => some (.a, .e)
  | .d | .e => none

theorem noOddCycleTwoOutput {a b d e : Value}
    (ha : a = arrow d b) (hb : b = arrow a e) : False := by
  let values : CycleVertexFour → Value
    | .a => a
    | .b => b
    | .d => d
    | .e => e
  have fits : Fits cycleEdgesTwoOutput values := by
    intro i l r edge
    cases i with
    | a => cases edge; exact ha
    | b => cases edge; exact hb
    | d => simp [cycleEdgesTwoOutput] at edge
    | e => simp [cycleEdgesTwoOutput] at edge
  have walk : Walk cycleEdgesTwoOutput .a [true, false] .a :=
    .output (by rfl) (.input (by rfl) .nil)
  exact noOddCycle fits walk (by decide)

private inductive CycleVertexSix where
  | a | b | c | d | e | f
  deriving DecidableEq

private def cycleEdgesThree : CycleVertexSix → Option (CycleVertexSix × CycleVertexSix)
  | .a => some (.b, .d)
  | .b => some (.e, .c)
  | .c => some (.f, .a)
  | .d | .e | .f => none

theorem noOddCycleThree {a b c d e f : Value}
    (ha : a = arrow b d) (hb : b = arrow e c) (hc : c = arrow f a) : False := by
  let values : CycleVertexSix → Value
    | .a => a
    | .b => b
    | .c => c
    | .d => d
    | .e => e
    | .f => f
  have fits : Fits cycleEdgesThree values := by
    intro i l r edge
    cases i with
    | a => cases edge; exact ha
    | b => cases edge; exact hb
    | c => cases edge; exact hc
    | d => simp [cycleEdgesThree] at edge
    | e => simp [cycleEdgesThree] at edge
    | f => simp [cycleEdgesThree] at edge
  have walk : Walk cycleEdgesThree .a [false, true, true] .a :=
    .input (by rfl) (.output (by rfl) (.output (by rfl) .nil))
  exact noOddCycle fits walk (by decide)

def negativeCases : List Term := [

  .lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.var 1))))),
  .lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.var 2))))),
  .lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 1) (.var 0))))),
  .lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 2) (.var 0))))),
  .lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 1) (.var 0))))),
  .lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 3)))) (.lam (.app (.var 2) (.var 0))))),
  .lam (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0)))) (.lam (.var 1)))),
  .lam (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 2) (.var 0)))) (.lam (.var 2)))),
  .lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0)) (.lam (.var 1)))),
  .lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 1)) (.lam (.var 2)))),
  .lam (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0)) (.lam (.var 1)))),
  .lam (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 1)) (.lam (.var 1)))),
  .lam (.lam (.app (.app (.lam (.lam (.app (.var 3) (.var 0)))) (.var 0)) (.lam (.var 2)))),
  .lam (.lam (.app (.app (.lam (.lam (.app (.var 3) (.var 0)))) (.var 1)) (.lam (.var 2)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.app (.var 0) (.lam (.var 1))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.lam (.var 3)))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 0) (.var 1))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.var 0))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.var 2))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 2) (.var 1))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 0))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 1))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 2))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 1) (.lam (.var 1))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 0)) (.var 0)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.var 0)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.var 1)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 2)) (.var 0)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.lam (.app (.var 2) (.var 1))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 0) (.lam (.var 1))))),
  .lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 1) (.lam (.var 1))))),
  .lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.var 1)))),
  .lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 1) (.var 0)))),
  .lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 3))))) (.lam (.app (.var 1) (.var 0)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.var 1)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 1) (.var 0)))),
  .lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 3))))) (.lam (.app (.var 1) (.var 0)))),
  .lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0)))) (.lam (.lam (.var 2)))),
  .lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0)) (.lam (.lam (.var 2)))),
  .lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0)) (.lam (.lam (.var 2)))),
  .lam (.app (.app (.lam (.var 0)) (.lam (.lam (.app (.var 2) (.var 1))))) (.lam (.var 1))),
  .lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 0))),
  .lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 1))),
  .lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.lam (.var 1))))) (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.lam (.var 0))) (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.lam (.var 1))) (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.lam (.app (.var 2) (.var 1))))) (.var 0)) (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.lam (.app (.var 3) (.var 1))))) (.var 0)) (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.var 0)) (.lam (.var 0))),
  .lam (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.var 0)) (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.app (.var 1) (.lam (.var 1))))) (.var 0)) (.lam (.var 1))),
  .lam (.app (.app (.lam (.lam (.app (.var 2) (.lam (.var 1))))) (.var 0)) (.lam (.var 1))),
  .app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.lam (.app (.var 1) (.lam (.var 2))))),
  .app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.app (.var 0) (.lam (.lam (.var 2))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.lam (.lam (.var 4)))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 0) (.var 2))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 1) (.var 2))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 2) (.var 0))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 2) (.var 1))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 0) (.lam (.var 2))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 0))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 1))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 2))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 0)) (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 1)) (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 2)) (.var 0)))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 2)) (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 0))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 1))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 2))))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 0)) (.lam (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.lam (.var 0)))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.lam (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 0))) (.var 0))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 1))) (.var 0))),
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 2))) (.var 0))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 0))))) (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 1))))) (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.lam (.lam (.var 3))))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.app (.var 0) (.var 1)))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.app (.var 1) (.var 0)))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 0)))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.lam (.var 0)) (.var 0))),
  .app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.lam (.var 1)) (.var 0))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 0))))) (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 1))))) (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.lam (.lam (.var 3))))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.app (.var 0) (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.app (.var 1) (.var 0)))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 0)))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 1)))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.lam (.var 0)) (.var 0))),
  .app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.lam (.var 1)) (.var 0))),
  .app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.lam (.var 0))),
  .app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.lam (.var 1))),
  .app (.lam (.app (.app (.var 0) (.lam (.app (.var 0) (.var 1)))) (.var 0))) (.lam (.var 0)),
  .app (.lam (.app (.app (.var 0) (.lam (.app (.var 1) (.var 0)))) (.var 0))) (.lam (.var 0)),
  .app (.app (.lam (.var 0)) (.lam (.lam (.app (.var 1) (.lam (.var 2)))))) (.lam (.var 0)),
  .app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.lam (.var 2)))))) (.lam (.var 0)),
  .app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 0))) (.lam (.var 0))
]
private theorem excluded000 : ¬ Positive.Typable
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded001 : ¬ Positive.Typable
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded002 : ¬ Positive.Typable
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 1) (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 1) (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded003 : ¬ Positive.Typable
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 2) (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 2) (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded004 : ¬ Positive.Typable
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 1) (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 1) (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded005 : ¬ Positive.Typable
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 3)))) (.lam (.app (.var 2) (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 3)))) (.lam (.app (.var 2) (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded006 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0)))) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0)))) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, loc0⟩, ⟨x5, y5, eq5, ⟨p6, loc1, loc2⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded007 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 2) (.var 0)))) (.lam (.var 2))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 2) (.var 0)))) (.lam (.var 2))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, loc0⟩, ⟨x5, y5, eq5, ⟨p6, loc1, loc2⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded008 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0)) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0)) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded009 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 1)) (.lam (.var 2))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 1)) (.lam (.var 2))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded010 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0)) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0)) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded011 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 1)) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 1)) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded012 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 3) (.var 0)))) (.var 0)) (.lam (.var 2))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 3) (.var 0)))) (.var 0)) (.lam (.var 2))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded013 : ¬ Positive.Typable
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 3) (.var 0)))) (.var 1)) (.lam (.var 2))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.lam (.app (.app (.lam (.lam (.app (.var 3) (.var 0)))) (.var 1)) (.lam (.var 2))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded014 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.app (.var 0) (.lam (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.app (.var 0) (.lam (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded015 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.lam (.var 3))))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.lam (.var 3))))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨x7, y7, eq7, ⟨x8, y8, eq8, loc2⟩⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded016 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 0) (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 0) (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded017 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded018 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded019 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 2) (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 2) (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded020 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded021 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded022 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded023 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 1) (.lam (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 1) (.lam (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded024 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 0)) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 0)) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded025 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded026 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded027 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 2)) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 2)) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded028 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.lam (.app (.var 2) (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.lam (.app (.var 2) (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded029 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 0) (.lam (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 0) (.lam (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded030 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 1) (.lam (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.var 2)))) (.lam (.app (.var 1) (.lam (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded031 : ¬ Positive.Typable
    (.lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded032 : ¬ Positive.Typable
    (.lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded033 : ¬ Positive.Typable
    (.lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 3))))) (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.lam (.app (.var 1) (.lam (.var 3))))) (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded034 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, ⟨x5, y5, eq5, loc1⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded035 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, ⟨x5, y5, eq5, loc1⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded036 : ¬ Positive.Typable
    (.lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 3))))) (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.lam (.app (.var 0) (.lam (.lam (.var 3))))) (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, ⟨x5, y5, eq5, loc1⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded037 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0)))) (.lam (.lam (.var 2))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.var 0)))) (.lam (.lam (.var 2))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, loc0⟩, ⟨x4, y4, eq4, ⟨p5, loc1, loc2⟩⟩⟩, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded038 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0)) (.lam (.lam (.var 2))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0)) (.lam (.lam (.var 2))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded039 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0)) (.lam (.lam (.var 2))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.var 0)) (.lam (.lam (.var 2))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, loc1⟩⟩⟩, loc2⟩, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded040 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.var 0)) (.lam (.lam (.app (.var 2) (.var 1))))) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.var 0)) (.lam (.lam (.app (.var 2) (.var 1))))) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, loc0⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc1, loc2⟩⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded041 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, loc0⟩, ⟨x4, y4, eq4, ⟨p5, loc1, ⟨x6, y6, eq6, loc2⟩⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded042 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, loc0⟩, ⟨x4, y4, eq4, ⟨p5, loc1, ⟨x6, y6, eq6, loc2⟩⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded043 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.lam (.var 1))))) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.var 0)) (.lam (.app (.var 1) (.lam (.var 1))))) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, loc0⟩, ⟨x4, y4, eq4, ⟨p5, loc1, ⟨x6, y6, eq6, loc2⟩⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded044 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.lam (.var 0))) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.lam (.var 0))) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, loc1⟩⟩⟩, ⟨x6, y6, eq6, loc2⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded045 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.lam (.var 1))) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.var 0)))) (.lam (.var 1))) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, loc1⟩⟩⟩, ⟨x6, y6, eq6, loc2⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded046 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.lam (.app (.var 2) (.var 1))))) (.var 0)) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.lam (.app (.var 2) (.var 1))))) (.var 0)) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded047 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.lam (.app (.var 3) (.var 1))))) (.var 0)) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.lam (.app (.var 3) (.var 1))))) (.var 0)) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc0, loc1⟩⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded048 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.var 0)) (.lam (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.var 0)) (.lam (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, ⟨x6, y6, eq6, loc1⟩⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded049 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.var 0)) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.var 0)) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, ⟨x6, y6, eq6, loc1⟩⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded050 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 1) (.lam (.var 1))))) (.var 0)) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 1) (.lam (.var 1))))) (.var 0)) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, ⟨x6, y6, eq6, loc1⟩⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded051 : ¬ Positive.Typable
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.lam (.var 1))))) (.var 0)) (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.lam (.app (.app (.lam (.lam (.app (.var 2) (.lam (.var 1))))) (.var 0)) (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨x0, y0, eq0, ⟨p1, ⟨p2, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc0, ⟨x6, y6, eq6, loc1⟩⟩⟩⟩, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded052 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.lam (.app (.var 1) (.lam (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.lam (.app (.var 1) (.lam (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded053 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.app (.var 0) (.lam (.lam (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.app (.var 0) (.lam (.lam (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, loc2, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded054 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.lam (.lam (.var 4))))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.lam (.lam (.var 4))))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨x7, y7, eq7, ⟨x8, y8, eq8, loc2⟩⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded055 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 0) (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 0) (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded056 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 1) (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 1) (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded057 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 2) (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 2) (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded058 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 2) (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.lam (.app (.var 2) (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded059 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 0) (.lam (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 0) (.lam (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded060 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded061 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded062 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.var 1) (.lam (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded063 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 0)) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 0)) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded064 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 1)) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 1)) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded065 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 2)) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 2)) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded066 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 2)) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.lam (.app (.lam (.var 2)) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded067 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 0)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 0)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, loc2, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded068 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 1)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 1)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, loc2, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded069 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 2)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.var 0) (.lam (.lam (.var 2)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, loc2, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded070 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 0)) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 0)) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, ⟨x6, y6, eq6, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded071 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.lam (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.lam (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, ⟨x6, y6, eq6, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded072 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.var 1)) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, ⟨x6, y6, eq6, loc2⟩, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded073 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 0))) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 0))) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc2⟩⟩, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded074 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 1))) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 1))) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc2⟩⟩, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded075 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 2))) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.var 1)))) (.lam (.app (.lam (.lam (.var 2))) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, loc1⟩⟩⟩, ⟨x4, y4, eq4, ⟨p5, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc2⟩⟩, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded076 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 0))))) (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 0))))) (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded077 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 1))))) (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 1))))) (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded078 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.lam (.lam (.var 3)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.lam (.lam (.var 3)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨x7, y7, eq7, ⟨x8, y8, eq8, loc2⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded079 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.app (.var 0) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.app (.var 0) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded080 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded081 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded082 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded083 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.lam (.var 0)) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.lam (.var 0)) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded084 : ¬ Positive.Typable
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.lam (.var 1)) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.lam (.app (.var 1) (.lam (.var 2))))) (.lam (.app (.lam (.var 1)) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨x2, y2, eq2, ⟨p3, loc0, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded085 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 0))))) (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 0))))) (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded086 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 1))))) (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 1))))) (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded087 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.lam (.lam (.var 3)))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.lam (.lam (.var 3)))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨x7, y7, eq7, ⟨x8, y8, eq8, loc2⟩⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded088 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.app (.var 0) (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.app (.var 0) (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded089 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.app (.var 1) (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.lam (.app (.var 1) (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨x6, y6, eq6, ⟨p7, loc2, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded090 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 0))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 0))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded091 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 1))))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.var 0) (.lam (.var 1))))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, loc2, ⟨x7, y7, eq7, loc3⟩⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded092 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.lam (.var 0)) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.lam (.var 0)) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded093 : ¬ Positive.Typable
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.lam (.var 1)) (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.var 0) (.lam (.lam (.var 2))))) (.lam (.app (.lam (.var 1)) (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, loc0, ⟨x3, y3, eq3, ⟨x4, y4, eq4, loc1⟩⟩⟩⟩, ⟨x5, y5, eq5, ⟨p6, ⟨x7, y7, eq7, loc2⟩, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded094 : ¬ Positive.Typable
    (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.lam (.var 0)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.lam (.var 0)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨p1, ⟨x2, y2, eq2, loc0⟩, ⟨x3, y3, eq3, ⟨p4, loc1, ⟨x5, y5, eq5, loc2⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded095 : ¬ Positive.Typable
    (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.lam (.var 1)))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.lam (.var 1)))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨p1, ⟨x2, y2, eq2, loc0⟩, ⟨x3, y3, eq3, ⟨p4, loc1, ⟨x5, y5, eq5, loc2⟩⟩⟩⟩, ⟨x6, y6, eq6, ⟨x7, y7, eq7, loc3⟩⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded096 : ¬ Positive.Typable
    (.app (.lam (.app (.app (.var 0) (.lam (.app (.var 0) (.var 1)))) (.var 0))) (.lam (.var 0))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.app (.var 0) (.lam (.app (.var 0) (.var 1)))) (.var 0))) (.lam (.var 0))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, loc0, ⟨x4, y4, eq4, ⟨p5, loc1, loc2⟩⟩⟩, loc3⟩⟩, ⟨x6, y6, eq6, loc4⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3 loc4
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded097 : ¬ Positive.Typable
    (.app (.lam (.app (.app (.var 0) (.lam (.app (.var 1) (.var 0)))) (.var 0))) (.lam (.var 0))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.lam (.app (.app (.var 0) (.lam (.app (.var 1) (.var 0)))) (.var 0))) (.lam (.var 0))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨x1, y1, eq1, ⟨p2, ⟨p3, loc0, ⟨x4, y4, eq4, ⟨p5, loc1, loc2⟩⟩⟩, loc3⟩⟩, ⟨x6, y6, eq6, loc4⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3 loc4
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded098 : ¬ Positive.Typable
    (.app (.app (.lam (.var 0)) (.lam (.lam (.app (.var 1) (.lam (.var 2)))))) (.lam (.var 0))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.app (.lam (.var 0)) (.lam (.lam (.app (.var 1) (.lam (.var 2)))))) (.lam (.var 0))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨p1, ⟨x2, y2, eq2, loc0⟩, ⟨x3, y3, eq3, ⟨x4, y4, eq4, ⟨p5, loc1, ⟨x6, y6, eq6, loc2⟩⟩⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded099 : ¬ Positive.Typable
    (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.lam (.var 2)))))) (.lam (.var 0))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.app (.lam (.var 0)) (.lam (.app (.var 0) (.lam (.lam (.var 2)))))) (.lam (.var 0))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨p1, ⟨x2, y2, eq2, loc0⟩, ⟨x3, y3, eq3, ⟨p4, loc1, ⟨x5, y5, eq5, ⟨x6, y6, eq6, loc2⟩⟩⟩⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

private theorem excluded100 : ¬ Positive.Typable
    (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 0))) (.lam (.var 0))) := by
  rintro ⟨g, a, valid, h⟩
  have equations := sourceEquations h (fun _ _ => False)
  change Equations (g.map (fun t => denote t (fun _ _ => False)))
    (.app (.app (.lam (.lam (.app (.var 0) (.lam (.var 1))))) (.lam (.var 0))) (.lam (.var 0))) _ at equations
  simp only [Equations] at equations
  rcases equations with ⟨p0, ⟨p1, ⟨x2, y2, eq2, ⟨x3, y3, eq3, ⟨p4, loc0, ⟨x5, y5, eq5, loc1⟩⟩⟩⟩, ⟨x6, y6, eq6, loc2⟩⟩, ⟨x7, y7, eq7, loc3⟩⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    at loc0 loc1 loc2 loc3
  grind only [arrowInj, noOddCycleTwo, noOddCycleTwoOutput, noOddCycleThree, noInputLoop]

theorem excluded {m : Term} (mem : m ∈ negativeCases) : ¬ Positive.Typable m := by
  simp only [negativeCases, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded000
  · exact excluded001
  · exact excluded002
  · exact excluded003
  · exact excluded004
  · exact excluded005
  · exact excluded006
  · exact excluded007
  · exact excluded008
  · exact excluded009
  · exact excluded010
  · exact excluded011
  · exact excluded012
  · exact excluded013
  · exact excluded014
  · exact excluded015
  · exact excluded016
  · exact excluded017
  · exact excluded018
  · exact excluded019
  · exact excluded020
  · exact excluded021
  · exact excluded022
  · exact excluded023
  · exact excluded024
  · exact excluded025
  · exact excluded026
  · exact excluded027
  · exact excluded028
  · exact excluded029
  · exact excluded030
  · exact excluded031
  · exact excluded032
  · exact excluded033
  · exact excluded034
  · exact excluded035
  · exact excluded036
  · exact excluded037
  · exact excluded038
  · exact excluded039
  · exact excluded040
  · exact excluded041
  · exact excluded042
  · exact excluded043
  · exact excluded044
  · exact excluded045
  · exact excluded046
  · exact excluded047
  · exact excluded048
  · exact excluded049
  · exact excluded050
  · exact excluded051
  · exact excluded052
  · exact excluded053
  · exact excluded054
  · exact excluded055
  · exact excluded056
  · exact excluded057
  · exact excluded058
  · exact excluded059
  · exact excluded060
  · exact excluded061
  · exact excluded062
  · exact excluded063
  · exact excluded064
  · exact excluded065
  · exact excluded066
  · exact excluded067
  · exact excluded068
  · exact excluded069
  · exact excluded070
  · exact excluded071
  · exact excluded072
  · exact excluded073
  · exact excluded074
  · exact excluded075
  · exact excluded076
  · exact excluded077
  · exact excluded078
  · exact excluded079
  · exact excluded080
  · exact excluded081
  · exact excluded082
  · exact excluded083
  · exact excluded084
  · exact excluded085
  · exact excluded086
  · exact excluded087
  · exact excluded088
  · exact excluded089
  · exact excluded090
  · exact excluded091
  · exact excluded092
  · exact excluded093
  · exact excluded094
  · exact excluded095
  · exact excluded096
  · exact excluded097
  · exact excluded098
  · exact excluded099
  · exact excluded100
end Problem5.Work.Q112NegativeTwelve
