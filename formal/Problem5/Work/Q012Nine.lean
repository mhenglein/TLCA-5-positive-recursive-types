import Problem5.Work.Q012Clients

namespace Problem5.Work.Q012Nine

open Omega

private abbrev s := Q012Clients.sLeaf
private abbrev k := Term.kestrel
private abbrev doubleS := Term.app s s
private abbrev doubleK := Term.app k k
private abbrev tailTy := Q012Clients.polyId
private abbrev fromTail (z : Ty) := Ty.arr tailTy z
private abbrev start := fromTail tailTy

/-- X = ∀A. T → A → T → A. The last K K supplies this type. -/
private abbrev supplied := Ty.all .star (fromTail (.arr (.var 0) (fromTail (.var 0))))
private abbrev step (z : Ty) := Ty.arr supplied (fromTail z)

/-- The literal argument of the outermost S, parameterized by SK or KK. -/
def argument (p : Term) := Term.app (.app doubleS (.app doubleS p)) doubleK

/-- Both argument trees have this very same closed type. -/
abbrev domain := fromTail (fromTail (fromTail start))
abbrev result := Ty.arr start (fromTail (fromTail start))

private theorem tailKind : HasKind d tailTy .star := .all (.arr (.var rfl) (.var rfl))
private theorem prefixKind (kz : HasKind d z .star) : HasKind d (fromTail z) .star :=
  .arr tailKind kz
private theorem suppliedKind : HasKind d supplied .star :=
  .all (prefixKind (.arr (.var rfl) (prefixKind (.var rfl))))

private theorem simpleK (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasType d [] k (.arr a (.arr b a)) :=
  .lam ka (.lam kb (.var rfl ka))

private theorem simpleS (ka : HasKind d a .star) (kb : HasKind d b .star)
    (kc : HasKind d c .star) :
    HasType d [] s (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) :=
  .lam (.arr ka (.arr kb kc)) (.lam (.arr ka kb) (.lam ka
    (.app (.app (.var rfl (.arr ka (.arr kb kc))) (.var rfl ka))
      (.app (.var rfl (.arr ka kb)) (.var rfl ka)))))

private theorem supply : HasType [] [] doubleK supplied := by
  apply HasType.gen
  have ka : HasKind [.star] (.var 0) .star := .var rfl
  exact .app (simpleK (.arr ka (prefixKind ka)) tailKind) (simpleK ka tailKind)

/-- This is a typing of S S itself, before it receives any argument. -/
private theorem doubleStep (kz : HasKind [] z .star) :
    HasType [] [] doubleS (.arr (step z) (step (fromTail z))) := by
  have inner : HasType [] [] s (.arr supplied (.arr (fromTail z) (fromTail (fromTail z)))) := by
    apply HasType.lam suppliedKind
    apply HasType.lam (prefixKind kz)
    apply HasType.lam tailKind
    have x : HasType [] [tailTy, fromTail z, supplied] (.var 2) supplied := .var rfl suppliedKind
    have specialized : HasType [] _ (.var 2) (fromTail (.arr z (fromTail z))) :=
      HasType.inst x kz
    exact .app (.app specialized (.var rfl tailKind)) (.app (.var rfl (prefixKind kz)) (.var rfl tailKind))
  exact .app (simpleS suppliedKind (prefixKind kz) (prefixKind (prefixKind kz))) inner

private theorem startSK : HasType [] [] (.app s k) (step start) := by
  let y := fromTail start
  have ks : HasKind [] start .star := prefixKind tailKind
  have ky : HasKind [] y .star := prefixKind ks
  have op : HasType [] [] s (.arr (.arr tailTy (.arr y start)) (step start)) := by
    apply HasType.lam (.arr tailKind (.arr ky ks))
    apply HasType.lam suppliedKind
    apply HasType.lam tailKind
    have g : HasType [] [tailTy, supplied, .arr tailTy (.arr y start)] (.var 1) supplied :=
      .var rfl suppliedKind
    have gi : HasType [] _ (.var 1) (fromTail y) := HasType.inst g tailKind
    exact .app (.app (.var rfl (.arr tailKind (.arr ky ks))) (.var rfl tailKind))
      (.app gi (.var rfl tailKind))
  have leaf : HasType [] [] k (.arr tailTy (.arr y start)) := by
    apply HasType.lam tailKind
    apply HasType.lam ky
    exact HasType.inst (HasType.var (i := 1) (g := [y, tailTy]) rfl tailKind) tailKind
  exact .app op leaf

private theorem startKK : HasType [] [] doubleK (step start) :=
  .app (simpleK (prefixKind (prefixKind tailKind)) suppliedKind) (simpleK tailKind tailKind)

private theorem argumentType (hp : HasType [] [] p (step start)) :
    HasType [] [] (argument p) domain := by
  have ks : HasKind [] start .star := prefixKind tailKind
  exact .app (.app (doubleStep (prefixKind ks)) (.app (doubleStep ks) hp)) supply

/-- A shared closed domain and codomain at both root applications. -/
theorem commonInterface :
    HasType [] [] s (.arr domain result) ∧
    HasType [] [] (argument (.app s k)) domain ∧ HasType [] [] (argument doubleK) domain :=
  ⟨simpleS tailKind tailKind (prefixKind (prefixKind tailKind)), argumentType startSK, argumentType startKK⟩

theorem bothRoots :
    HasType [] [] (.app s (argument (.app s k))) result ∧
    HasType [] [] (.app s (argument doubleK)) result :=
  ⟨.app commonInterface.1 commonInterface.2.1, .app commonInterface.1 commonInterface.2.2⟩

end Problem5.Work.Q012Nine
