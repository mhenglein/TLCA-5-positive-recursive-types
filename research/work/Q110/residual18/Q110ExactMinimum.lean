import Problem5.Work.Q110SizeSeventeen
import Problem5.Work.Q110Minimum

namespace Problem5.Work.Q110ExactMinimum
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)
open Q110SizeEleven (SeparatesAt)
open Q110Minimum (witness)

theorem minimum : SeparatesAt 18 ∧ ∀ n, SeparatesAt n → 18 ≤ n := by
  refine ⟨Q110Minimum.separatorAt18, ?_⟩
  rintro n ⟨m, sc, sz, hp, hn⟩
  rw [← sz]
  exact Q110SizeSeventeen.eighteenNodeLowerBound sc hp hn

theorem smallest :
    InScope 0 witness ∧ nodes witness = 18 ∧
    Positive.Typable witness ∧ ¬ Omega.Typable witness ∧
    ∀ m, InScope 0 m → Positive.Typable m → ¬ Omega.Typable m → nodes witness ≤ nodes m := by
  refine ⟨Q110Minimum.closed, Q110Minimum.size, ⟨[],_,by simp,Q110Minimum.positive⟩,
    Q110Minimum.noOmega, ?_⟩
  rw [Q110Minimum.size]
  exact fun _ => Q110SizeSeventeen.eighteenNodeLowerBound

end Problem5.Work.Q110ExactMinimum
