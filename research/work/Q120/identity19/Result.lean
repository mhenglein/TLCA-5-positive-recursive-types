import Problem5.Work.Coverage
import Problem5.Work.Rows
import Problem5.Work.Q120NamesSource

namespace Problem5.Work.Q120Identity19
open Q001Basis (InScope)
open Q039LinearExpansion (nodes)

/-- Every closed 11-node argument satisfies the implication on the same subject. -/
theorem noSeparator (u : Term) (sc : InScope 0 u) (sz : nodes u = 11) :
    Positive.Typable (subject u) → Omega.Typable (subject u) :=
  finish covered exactShapes reservedTyped sc sz

theorem named (u : Term) (sc : InScope 0 u) (sz : nodes u = 11)
    (hp : Q120NamesSource.NamedPositive (subject u)) :
    Q120Names.NamedTyping (subject u) :=
  Q120Names.named (closed sc) (noSeparator u sc sz (Q120NamesSource.indexed hp))

/-- The statement in terms of the cost of the complete application. -/
theorem atNineteen (u : Term) (sc : InScope 0 u) (cost : nodes (subject u) = 19) :
    ¬ (Positive.Typable (subject u) ∧ ¬ Omega.Typable (subject u)) := by
  change 7 + nodes u + 1 = 19 at cost
  exact fun ⟨hp,hn⟩ => hn (noSeparator u sc (by omega) hp)

-- Missing, extra or misdirected hints must fail. C182 cannot be a direct exception.
example : check reserved [Q110Double.callback] [] = false := rfl
example : check reserved [] [.typed .direct] = false := rfl
example : check reserved [Q110Double.callback] [.typed .direct] = false := by decide +kernel
example : check reserved [Q110Double.callback] [.typed (.strict (.var 0))] = false := rfl

end Problem5.Work.Q120Identity19
