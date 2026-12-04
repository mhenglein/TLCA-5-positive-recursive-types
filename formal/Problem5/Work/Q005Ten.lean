import Problem5.Work.Q005Mixed

namespace Problem5.Work.Q005Ten

open Omega
open Q005Domains (sComb)
open Q005Mixed (polyK)

/-- Literal subtrees of the nine-leaf child and its ten-leaf parent. -/
def duplicator : Term := .app (.app sComb sComb) (.app sComb Term.kestrel)
def compose : Term := .app (.app sComb (.app Term.kestrel sComb)) Term.kestrel
def child : Term := .app (.app duplicator compose) Term.kestrel
def survivor : Term := .app sComb child

private theorem simpleS (ka : HasKind d a .star) (kb : HasKind d b .star)
    (kc : HasKind d c .star) :
    HasType d g sComb (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) := by
  have kf := ka.arr (kb.arr kc)
  have kg := ka.arr kb
  exact .lam kf (.lam kg (.lam ka (.app (.app (.var rfl kf) (.var rfl ka))
    (.app (.var rfl kg) (.var rfl ka)))))

private theorem simpleK (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasType d g Term.kestrel (.arr a (.arr b a)) := .lam ka (.lam kb (.var rfl ka))

private theorem kk : HasKind d polyK .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem closedK : HasType d g Term.kestrel polyK :=
  .gen (.gen (simpleK (.var rfl) (.var rfl)))

/-- (S S)(S K) accepts a binary operator with two inputs of the same type. -/
theorem duplicatorAt (ka : HasKind d a .star) (kc : HasKind d c .star) :
    let r := Ty.arr a (.arr a c)
    HasType d g duplicator (.arr r (.arr a c)) := by
  intro r
  have kac := ka.arr kc
  have kr : HasKind d r .star := ka.arr kac
  have sk : HasType d g (.app sComb Term.kestrel) (.arr r (.arr a a)) :=
    .app (simpleS ka kac ka) (simpleK ka kac)
  exact Q005Mixed.doubleSAt kr ka ka kc (fun hx => hx) sk

private abbrev three (d : List Kind) := Kind.star :: Kind.star :: Kind.star :: d
private abbrev u := Ty.var 2
private abbrev v := Ty.var 1
private abbrev w := Ty.var 0
private abbrev c := Ty.arr u (.arr v (.arr w u))

/-- The literal S (K S) K composes two inhabitants of the polymorphic K type. -/
theorem composeAt : HasType (three d) g compose (.arr polyK (.arr polyK c)) := by
  have ku : HasKind (three d) u .star := .var rfl
  have kv : HasKind (three d) v .star := .var rfl
  have kw : HasKind (three d) w .star := .var rfl
  have wu := kw.arr ku
  have kc := ku.arr (kv.arr wu)
  let fType := Ty.arr u polyK
  have kf : HasKind (three d) fType .star := ku.arr kk
  have inner : HasType (three d) g sComb (.arr fType (.arr polyK c)) := by
    let ctx := u :: polyK :: fType :: g
    have z : HasType (three d) ctx (.var 0) u := .var rfl ku
    have fn : HasType (three d) ctx (.var 2) fType := .var rfl kf
    have arg : HasType (three d) ctx (.var 1) polyK := .var rfl kk
    have gz : HasType (three d) ctx (.app (.var 1) (.var 0)) (.arr w u) :=
      .app (.inst (.inst arg ku) kw) z
    have fz := HasType.app fn z
    have used : HasType (three d) ctx (.app (.var 2) (.var 0))
        (.arr (.arr w u) (.arr v (.arr w u))) := .inst (.inst fz wu) kv
    exact .lam kf (.lam kk (.lam ku (.app used gz)))
  have innerKind := kf.arr (kk.arr kc)
  exact .app (.app (simpleS kk kf (kk.arr kc)) (.app (simpleK innerKind kk) inner))
    (simpleK kk ku)

/-- The closed nine-leaf child returns its first argument at three independent types. -/
theorem childAt : HasType (three d) g child c :=
  .app (.app (duplicatorAt kk (.arr (.var rfl) (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))))
    composeAt) closedK

theorem childScheme :
    HasType [] [] child (.all .star (.all .star (.all .star c))) :=
  .gen (.gen (.gen childAt))

theorem survivorScheme :
    HasType [] [] survivor (.all .star (.all .star (.all .star
      (.arr (.arr u v) (.arr u (.arr w u)))))) :=
  .gen (.gen (.gen (.app (simpleS (.var rfl) (.var rfl) (.arr (.var rfl) (.var rfl))) childAt)))

/-- Expose an arrow on f and another on f x. The two bottom-typed binders supply
the required operands. The premise functions may use constructor conversion. -/
theorem sFromTwoArrows (kt : HasKind d t .star) (ka : HasKind d a .star)
    (kc : HasKind d c' .star) (ht : HasType d g m t)
    (first : ∀ {ctx f}, HasType d ctx f t → HasType d ctx f (.arr a b))
    (second : ∀ {ctx fx}, HasType d ctx fx b → HasType d ctx fx (.arr c' r)) :
    HasType d g (.app sComb m) (.arr Q005.bottom (.arr Q005.bottom r)) := by
  let bot := Q005.bottom
  have kbot : HasKind d bot .star := .all (.var rfl)
  let ctx := bot :: bot :: t :: g
  have f : HasType d ctx (.var 2) t := .var rfl kt
  have handler : HasType d ctx (.var 1) bot := .var rfl kbot
  have x : HasType d ctx (.var 0) bot := .var rfl kbot
  have fx := HasType.app (first f) (.inst x ka)
  have gx : HasType d ctx (.app (.var 1) (.var 0)) c' := .app (.inst handler (kbot.arr kc)) x
  exact .app (.lam kt (.lam kbot (.lam kbot (.app (second fx) gx)))) ht

end Problem5.Work.Q005Ten
