import Problem5.Work.Q080NormalTelescopeSyntax
import Problem5.Work.Q074Direction

namespace Problem5.Work.Q080NormalTelescopeControl

open Q080NormalTelescopeSyntax

open Q071Principal Q074Iterator Q074Anchors

/-- In each positive iterator λa.(λx.x^(n+1) a) K, the first K parameter
    is selected, the second is unselected, and the final K body makes no calls. -/
theorem iteratorBinders (n i : Nat) (hi : i < 2) :
    let M := iterator (n+1)
    Selected M (vertex (Literal M) (.body (.arg (binderSite (.var 1) 2 i)))) ↔ i = 0 := by
  have link := ((Q074Direction.uniqueLink n).2 (loopHead (n+1)) (kestrelHead (n+1))).2 ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,_,destination,_⟩ := link
  exact binderSelectedIff (k := 2) (i := i) (client := Q010.iterTerm (.var 0) (.var 1) (n+1))
    (.lam .hole) (HeadAt.var (j := 1)) (by decide) (positiveIterator (n+1)) (iteratorAtMostTwo _)
    destination.2.1 hi

end Problem5.Work.Q080NormalTelescopeControl
