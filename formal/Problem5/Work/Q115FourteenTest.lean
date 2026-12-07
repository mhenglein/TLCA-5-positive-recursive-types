import Problem5.Work.Q115ShapeTyping
import Problem5.Work.Q115Positive
import Problem5.Work.Q115NegativeFast
import Problem5.Work.Q110OrdinaryEleven

namespace Problem5.Work.Q115FourteenTest

/-- Each successful branch supplies a target typing or a proof that no source typing exists. -/
def fallback (m : Term) : Bool :=
  Q115ShapeTyping.direct m || Q110FiniteTyping.covered m || Q110OrdinaryEleven.ordinary m ||
    Q115NegativeFast.hit m || Q115Positive.terms.contains m

theorem fallbackSound (ok : fallback m = true) (positive : Positive.Typable m) : Omega.Typable m := by
  rcases Bool.or_eq_true_iff.mp ok with earlier | listed
  · rcases Bool.or_eq_true_iff.mp earlier with earlier | excluded
    · rcases Bool.or_eq_true_iff.mp earlier with early | ordinary
      · rcases Bool.or_eq_true_iff.mp early with direct | covered
        · exact Q115ShapeTyping.directSound direct
        · exact Q110FiniteTyping.coveredSound covered positive
      · exact Q110OrdinaryEleven.ordinarySound ordinary
    · exact False.elim (Q115NegativeFast.hitSound excluded positive)
  · exact Q115Positive.typable (List.contains_iff_mem.mp listed)

end Problem5.Work.Q115FourteenTest
