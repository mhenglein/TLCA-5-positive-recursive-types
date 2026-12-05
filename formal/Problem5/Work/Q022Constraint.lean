import Problem5.Work.Q021Matching

namespace Problem5.Work.Q022Constraint

private def second : Term := .lam (.lam (.var 0))
private def call (pick : Term) : Term :=
  .app (.app (.app (.var 3) pick) (.var 2)) (.var 1)

def client : Term :=
  .lam (.lam (.lam (.lam (.app (.app (.var 0) (call Term.kestrel)) (call second)))))

open Omega
private abbrev p := Q019FixedType.P
private abbrev q := Ty.arr p p
private abbrev leftTy := Ty.arr p (.arr q p)
private abbrev rightTy := Ty.arr p (.arr q q)
private theorem pk : HasKind d p .star := .all (.arr (.var rfl) (.var rfl))
private theorem qk : HasKind d q .star := .arr pk pk
private theorem lk : HasKind d leftTy .star := .arr pk (.arr qk pk)
private theorem rk : HasKind d rightTy .star := .arr pk (.arr qk qk)

/-- The collector receives different proper types while the variable u keeps P. -/
theorem targetAtIdentity :
    HasType [] [] client (.arr p (.arr p (.arr q (.arr leftTy p)))) := by
  apply HasType.lam pk
  apply HasType.lam pk
  apply HasType.lam qk
  apply HasType.lam lk
  have mark : HasType [] [leftTy,q,p,p] (.var 3) p := .var rfl pk
  have useL : HasType [] [leftTy,q,p,p] (.var 3) (.arr leftTy leftTy) := .inst mark lk
  have useR : HasType [] [leftTy,q,p,p] (.var 3) (.arr rightTy rightTy) := .inst mark rk
  have selL : HasType [] [leftTy,q,p,p] Term.kestrel leftTy := .lam pk (.lam qk (.var rfl pk))
  have selR : HasType [] [leftTy,q,p,p] second rightTy := .lam pk (.lam qk (.var rfl qk))
  have lhs := HasType.app (HasType.app (HasType.app useL selL) (.var (i := 2) rfl pk)) (.var (i := 1) rfl qk)
  have rhs := HasType.app (HasType.app (HasType.app useR selR) (.var (i := 2) rfl pk)) (.var (i := 1) rfl qk)
  exact .app (.app (.var rfl lk) lhs) rhs

theorem literalApplication : HasType [] [] (.app client Term.identity) (.arr p (.arr q (.arr leftTy p))) :=
  .app targetAtIdentity Omega.polymorphicIdentity

private abbrev atom := Positive.Ty.var 0
private abbrev select := Positive.Ty.arr atom (.arr atom atom)

theorem positiveApplication : Positive.HasType [] (.app client Term.identity)
    (.arr atom (.arr atom (.arr select atom))) := by
  have body : Positive.HasType [] client (.arr (.arr select select) (.arr atom (.arr atom (.arr select atom)))) := by
    apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    apply Positive.HasType.lam rfl
    have sub (pick : Term) (sel : Positive.HasType [select,atom,atom,.arr select select] pick select) :
        Positive.HasType [select,atom,atom,.arr select select] (call pick) atom :=
      .app (.app (.app (.var rfl rfl) sel) (.var rfl rfl)) (.var rfl rfl)
    exact .app (.app (.var rfl rfl) (sub _ (.lam rfl (.lam rfl (.var rfl rfl)))))
      (sub _ (.lam rfl (.lam rfl (.var rfl rfl))))
  exact .app body (.lam rfl (.var rfl rfl))

end Problem5.Work.Q022Constraint
