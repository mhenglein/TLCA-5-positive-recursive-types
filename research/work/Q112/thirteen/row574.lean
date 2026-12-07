import Problem5.Work.Q038SourceSemantics
import Problem5.Work.Q112SizeThirteenList

namespace Problem5.Work.Q112Index574

open Problem5
open Positive
open Q038SourceSemantics

def index574 : Term :=
  .app
    (.lam (.app (.var 0) (.lam (.lam (.lam (.var 2))))))
    (.lam (.app (.var 0) (.lam (.var 1))))

set_option maxRecDepth 10000 in
example : Q112SizeThirteenList.negativeCases[574]? = some index574 := rfl

def index574Repr : Nat → Site index574
  | 1 => .fn (.body (.arg (.body .binder)))
  | 2 => .fn (.body (.arg (.body (.body .binder))))
  | 3 => .fn (.body (.arg (.body (.body .result))))
  | 5 => .arg .binder
  | 6 => .arg (.body (.arg .binder))
  | 7 => .arg (.body (.arg .result))
  | 8 => .arg (.body .result)
  | _ => .result

def index574Edges : Nat → Option (Nat × Nat)
  | i => if i = 3 then some (2, 7)
      else if i = 5 then some (7, 8)
      else if i = 7 then some (6, 5)
      else if i = 8 then some (1, 3)
      else none

set_option maxHeartbeats 2000000 in
theorem index574Supported : Supported index574 index574Repr index574Edges := by
  intro g v laws i l r edge
  simp only [index574, RawLaws] at laws
  obtain ⟨topApp, rest⟩ := laws
  obtain ⟨left, right⟩ := rest
  obtain ⟨fLam, rest⟩ := left
  obtain ⟨fApp, rest⟩ := rest
  obtain ⟨fVar, rest⟩ := rest
  obtain ⟨l1Lam, rest⟩ := rest
  obtain ⟨l2Lam, rest⟩ := rest
  obtain ⟨l3Lam, uVar⟩ := rest
  obtain ⟨gLam, rest⟩ := right
  obtain ⟨gApp, rest⟩ := rest
  obtain ⟨gVar, rest⟩ := rest
  obtain ⟨zLam, zVar⟩ := rest
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at fVar uVar gVar zVar
  have xEqG : v (.fn .binder) = v (.arg .result) :=
    (arrowInj (fLam.symm.trans topApp)).1
  have xEqArrow : v (.fn .binder) =
      arrow (v (.fn (.body (.arg .result))))
        (v (.fn (.body .result))) := by
    exact fVar.trans fApp
  have gEqArrow : v (.arg .binder) =
      arrow (v (.arg (.body (.arg .result))))
        (v (.arg (.body .result))) := by
    exact gVar.trans gApp
  have uEqG : v (.fn (.body (.arg .result))) = v (.arg .binder) := by
    exact (arrowInj (xEqArrow.symm.trans (xEqG.trans gLam))).1
  have uBinderEqZ : v (.fn (.body (.arg .binder))) =
      v (.arg (.body (.arg .result))) := by
    exact (arrowInj (l1Lam.symm.trans (uEqG.trans gEqArrow))).1
  have uTwoEqR : v (.fn (.body (.arg (.body .result)))) =
      v (.arg (.body .result)) := by
    exact (arrowInj (l1Lam.symm.trans (uEqG.trans gEqArrow))).2
  have forced3 : v (.fn (.body (.arg (.body (.body .result))))) =
      arrow (v (.fn (.body (.arg (.body (.body .binder))))))
        (v (.arg (.body (.arg .result)))) := by
    have bodyEqZ : v (.fn (.body (.arg (.body (.body (.body .result)))))) =
        v (.arg (.body (.arg .result))) := uVar.symm.trans uBinderEqZ
    exact l3Lam.trans (congrArg (arrow (v (.fn (.body (.arg
      (.body (.body .binder))))))) bodyEqZ)
  have forced7 : v (.arg (.body (.arg .result))) =
      arrow (v (.arg (.body (.arg .binder)))) (v (.arg .binder)) := by
    exact zLam.trans (congrArg (arrow (v (.arg (.body (.arg .binder)))))
      zVar.symm)
  have forced5 : v (.arg .binder) =
      arrow (v (.arg (.body (.arg .result)))) (v (.arg (.body .result))) :=
    gEqArrow
  have forced8 : v (.arg (.body .result)) =
      arrow (v (.fn (.body (.arg (.body .binder)))))
        (v (.fn (.body (.arg (.body (.body .result)))))) := by
    exact uTwoEqR.symm.trans l2Lam
  by_cases h3 : i = 3
  · subst i
    simp only [index574Edges] at edge
    rcases edge with ⟨rfl, rfl⟩
    change v (.fn (.body (.arg (.body (.body .result))))) =
      arrow (v (.fn (.body (.arg (.body (.body .binder))))))
        (v (.arg (.body (.arg .result))))
    exact forced3
  · by_cases h5 : i = 5
    · subst i
      simp only [index574Edges, if_neg h3] at edge
      rcases edge with ⟨rfl, rfl⟩
      change v (.arg .binder) =
        arrow (v (.arg (.body (.arg .result))))
          (v (.arg (.body .result)))
      exact forced5
    · by_cases h7 : i = 7
      · subst i
        simp only [index574Edges, if_neg h3, if_neg h5] at edge
        rcases edge with ⟨rfl, rfl⟩
        change v (.arg (.body (.arg .result))) =
          arrow (v (.arg (.body (.arg .binder))))
            (v (.arg .binder))
        exact forced7
      · by_cases h8 : i = 8
        · subst i
          simp only [index574Edges, if_neg h3, if_neg h5, if_neg h7] at edge
          rcases edge with ⟨rfl, rfl⟩
          change v (.arg (.body .result)) =
            arrow (v (.fn (.body (.arg (.body .binder)))))
              (v (.fn (.body (.arg (.body (.body .result))))))
          exact forced8
        · simp only [index574Edges, h3, h5, h7, h8] at edge
          cases edge

theorem index574SourceExcluded : ¬ HasType g index574 a := by
  have walk : Walk index574Edges 3 [true, true, false, true, true, true] 3 := by
    apply Walk.output (i := 3) (l := 2) (r := 7)
    · simp [index574Edges]
    apply Walk.output (i := 7) (l := 6) (r := 5)
    · simp [index574Edges]
    apply Walk.input (i := 5) (l := 7) (r := 8)
    · simp [index574Edges]
    apply Walk.output (i := 7) (l := 6) (r := 5)
    · simp [index574Edges]
    apply Walk.output (i := 5) (l := 7) (r := 8)
    · simp [index574Edges]
    apply Walk.output (i := 8) (l := 1) (r := 3)
    · simp [index574Edges]
    exact Walk.nil
  exact excludesByCycle index574Supported walk (by rfl)

theorem index574PositiveExcluded : ¬ Positive.Typable index574 := by
  rintro ⟨g, a, valid, h⟩
  exact index574SourceExcluded h

end Problem5.Work.Q112Index574
