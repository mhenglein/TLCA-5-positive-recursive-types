import Problem5.Work.Q051ConflictPackages
import Problem5.Work.Q049KCycle

namespace Problem5.Work.Q051UniformInput

open Omega Q043ConsumerSets

/-- λf q j w. j (q f) (q (λx. j (f (λz.x)) (x w))). -/
def subject : Term := .lam (.lam (.lam (.lam
  (.app (.app (.var 1) (.app (.var 2) (.var 3)))
    (.app (.var 2) (.lam (.app (.app (.var 2) (.app (.var 4) (.lam (.var 1))))
      (.app (.var 0) (.var 1)))))))))

private abbrev r := Q049KCycle.stream
private abbrev o := Positive.Ty.var 0
private abbrev f := Positive.Ty.arr r r
private abbrev q := Positive.Ty.arr f r
private abbrev j := Positive.Ty.arr r (.arr r r)

/-- At the sole conflicting function class the retained input and its constant abstraction both have R. -/
theorem positive : Positive.HasType [] subject (.arr f (.arr q (.arr j (.arr o r)))) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (.app (.var rfl rfl) (.app (.var rfl rfl) (.var rfl rfl)))
  apply Positive.HasType.app (.var rfl rfl)
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app
  · apply Positive.HasType.app (.var rfl rfl)
    apply Positive.HasType.app (.var rfl rfl)
    exact .fold (b := .arr (.var 1) (.var 0)) rfl (.lam rfl (.var rfl rfl))
  · exact .app (.unfold (b := .arr (.var 1) (.var 0)) (.var rfl rfl)) (.var rfl rfl)

/-- The obligation for the marked incoming argument fails for every possible fixed declaration. -/
theorem noUniformInput (ka : HasKind d a .star) :
    ¬ HasType d (a :: g) (.lam (.var 1)) a :=
  fun body => Q049KCycle.noEndomorphism (.lam ka body)

private abbrev bot := Q025UniversalDomains.bottom
private theorem pb : Proper d bot := .all (.var rfl)
private theorem v {i : Nat} (loc : g[i]? = some bot) (t : Proper d a) :
    SystemF d g (.var i) a := .inst (.var loc pb) t

/-- In the literal target term, f can receive the constant abstraction at B→B while x is declared at B. -/
theorem target : SystemF [] [] subject (.arr bot (.arr bot (.arr bot (.arr bot bot)))) := by
  apply SystemF.lam pb
  apply SystemF.lam pb
  apply SystemF.lam pb
  apply SystemF.lam pb
  apply SystemF.app (.app (v rfl (.arr pb (.arr pb pb))) (.app (v rfl (.arr pb pb)) (.var rfl pb)))
  apply SystemF.app (v rfl (.arr (.arr pb pb) pb))
  apply SystemF.lam pb
  apply SystemF.app
  · apply SystemF.app (v rfl (.arr pb (.arr pb pb)))
    exact .app (v rfl (.arr (.arr pb pb) pb)) (.lam pb (.var rfl pb))
  · exact .app (v rfl (.arr pb pb)) (.var rfl pb)

end Problem5.Work.Q051UniformInput
