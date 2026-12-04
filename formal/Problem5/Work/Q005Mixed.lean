import Problem5.Work.Q005Domains

namespace Problem5.Work.Q005Mixed

open Omega
open Q005Domains (sComb)

private theorem ordinaryS (ka : HasKind d a .star) (kb : HasKind d b .star)
    (kc : HasKind d c .star) :
    HasType d g sComb (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) := by
  have kf := ka.arr (kb.arr kc)
  have kg := ka.arr kb
  exact .lam kf (.lam kg (.lam ka (.app (.app (.var rfl kf) (.var rfl ka))
    (.app (.var rfl kg) (.var rfl ka)))))

private theorem ordinaryK (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasType d g Term.kestrel (.arr a (.arr b a)) :=
  .lam ka (.lam kb (.var rfl ka))

/-- x is used at R as the argument of H, and at A → B → C as the argument of S. -/
theorem doubleSAt (kr : HasKind d r .star) (ka : HasKind d a .star)
    (kb : HasKind d b .star) (kc : HasKind d c .star)
    (use : ∀ {g x}, HasType d g x r → HasType d g x (.arr a (.arr b c)))
    (hh : HasType d g h (.arr r (.arr a b))) :
    HasType d g (.app (.app sComb sComb) h) (.arr r (.arr a c)) := by
  let f := Ty.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))
  let t := Ty.arr r (.arr a b)
  have kf : HasKind d f .star := (ka.arr (kb.arr kc)).arr ((ka.arr kb).arr (ka.arr kc))
  have kt : HasKind d t .star := kr.arr (ka.arr kb)
  have x : HasType d (r :: t :: f :: g) (.var 0) r := .var rfl kr
  have outer : HasType d g sComb (.arr f (.arr t (.arr r (.arr a c)))) :=
    .lam kf (.lam kt (.lam kr (.app (.app (.var rfl kf) (use x))
      (.app (.var rfl kt) x))))
  exact .app (.app outer (ordinaryS ka kb kc)) hh

def polyK : Ty := .all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))

private theorem polyKKind : HasKind d polyK .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem polyKTyping : HasType d g Term.kestrel polyK :=
  .gen (.gen (ordinaryK (.var rfl) (.var rfl)))

-- Under a quantifier the substitution and renaming are both lifted.
private theorem cancelRename (t : Ty) (r : Nat → Nat) (s : Nat → Ty)
    (undo : ∀ i, s (r i) = .var i) : (t.rename r).subst s = t := by
  induction t generalizing r s with
  | var i => exact undo i
  | arr _ _ ha hb | app _ _ ha hb =>
    simp [Ty.rename, Ty.subst, ha r s undo, hb r s undo]
  | abs _ _ ih | all _ _ ih =>
    simp only [Ty.rename, Ty.subst]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ n => simp [upRen, liftSub, undo, Ty.rename]

private theorem projectAt (ka : HasKind d a .star) (kb : HasKind d b .star)
    (hx : HasType d g x polyK) : HasType d g x (.arr a (.arr b a)) := by
  have once : HasType d g x (.all .star (.arr (a.rename Nat.succ)
      (.arr (.var 0) (a.rename Nat.succ)))) := .inst hx ka
  have back : instantiate (a.rename Nat.succ) b = a := cancelRename a Nat.succ _ (fun _ => rfl)
  have twice := HasType.inst once kb
  simp only [instantiate, Ty.subst] at back twice
  rw [back] at twice
  exact twice

/-- E₀ = K K and Eₙ₊₁ = (S S) Eₙ, with each combinator fully expanded. -/
def iterate : Nat → Term
  | 0 => .app Term.kestrel Term.kestrel
  | n+1 => .app (.app sComb sComb) (iterate n)

def frontier (n : Nat) : Term := .app sComb (.app (iterate n) Term.kestrel)

theorem iterateTyping (n : Nat) (ka : HasKind d a .star) :
    HasType d g (iterate (n+1)) (.arr polyK (.arr a a)) := by
  induction n with
  | zero =>
    have kaa := ka.arr ka
    have seed : HasType d g (iterate 0) (.arr polyK (.arr a (.arr a a))) :=
      .app (ordinaryK (ka.arr kaa) polyKKind) (ordinaryK ka ka)
    exact doubleSAt polyKKind ka kaa ka (projectAt ka kaa) seed
  | succ n ih => exact doubleSAt polyKKind ka ka ka (projectAt ka ka) ih

theorem frontierTyping (n : Nat) (kv : HasKind d v .star) (kw : HasKind d w .star) :
    let a := Ty.arr v w
    HasType d g (frontier (n+1)) (.arr (.arr a v) (.arr a w)) := by
  exact .app (ordinaryS (kv.arr kw) kv kw) (.app (iterateTyping n (kv.arr kw)) polyKTyping)

section Source

private def tailBody : Positive.Ty := .arr (.var 1) (.var 0)

def tailType : Positive.Ty := .mu tailBody

private theorem sourceS (ka : Positive.valid a = true) (kb : Positive.valid b = true)
    (kc : Positive.valid c = true) :
    Positive.HasType g sComb (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) := by
  have kf : Positive.valid (.arr a (.arr b c)) = true := by simp [Positive.valid, ka, kb, kc]
  have kg : Positive.valid (.arr a b) = true := by simp [Positive.valid, ka, kb]
  exact .lam kf (.lam kg (.lam ka (.app (.app (.var rfl kf) (.var rfl ka))
    (.app (.var rfl kg) (.var rfl ka)))))

/-- One fold in the second K of the seed makes every iterate accept the same K. -/
theorem iteratePositive (n : Nat) :
    let a := tailType
    let x := Positive.Ty.arr a (.arr a a)
    Positive.HasType g (iterate n) (.arr x (.arr a a)) := by
  intro a x
  induction n with
  | zero =>
    have inner : Positive.HasType g Term.kestrel (.arr a a) :=
      .lam rfl (.fold (b := tailBody) rfl (.lam rfl (.var rfl rfl)))
    exact .app (.lam rfl (.lam rfl (.var rfl rfl))) inner
  | succ n ih =>
    have right : Positive.HasType g sComb (.arr x (.arr (.arr a a) (.arr a a))) :=
      sourceS (a := a) (b := a) (c := a) rfl rfl rfl
    exact .app (.app (sourceS (a := x) (b := .arr a a) (c := .arr a a) rfl rfl rfl) right) ih

/-- The outer S unfolds the result of f x to feed it g x. -/
theorem frontierPositive (n : Nat) :
    let a := tailType
    Positive.HasType [] (frontier n) (.arr (.arr a (.var 0)) (.arr a a)) := by
  intro a
  let x := Positive.Ty.arr a (.arr a a)
  have arg : Positive.HasType [] Term.kestrel x := .lam rfl (.lam rfl (.var rfl rfl))
  have outer : Positive.HasType [] sComb
      (.arr (.arr a a) (.arr (.arr a (.var 0)) (.arr a a))) :=
    .lam rfl (.lam rfl (.lam rfl (.app
      (.unfold (b := tailBody) (.app (.var rfl rfl) (.var rfl rfl)))
      (.app (.var rfl rfl) (.var rfl rfl)))))
  exact .app outer (.app (iteratePositive n) arg)

end Source
/-- λx y.(y x) (x (y (λz.x))). The z binder is fresh. -/
def wrappedArgument : Term :=
  .lam (.lam (.app (.app (.var 0) (.var 1))
    (.app (.var 1) (.app (.var 0) (.lam (.var 2))))))

private def wrapBody : Positive.Ty := .arr (.arr (.var 0) (.var 1)) (.var 0)

def wrapCarrier : Positive.Ty := .mu wrapBody

theorem wrappedPositive : Positive.HasType [] wrappedArgument
    (.arr wrapCarrier (.arr (.arr wrapCarrier (.arr wrapCarrier (.var 0))) (.var 0))) := by
  let t := wrapCarrier
  let q := Positive.Ty.arr t (.var 0)
  let yType := Positive.Ty.arr t q
  have x : Positive.HasType [yType,t] (.var 1) t := .var rfl rfl
  have y : Positive.HasType [yType,t] (.var 0) yType := .var rfl rfl
  have wrapped : Positive.HasType [yType,t] (.lam (.var 2)) t :=
    .fold (b := wrapBody) rfl (.lam rfl (.var rfl rfl))
  exact .lam rfl (.lam rfl (.app (.app y x) (.app (.unfold (b := wrapBody) x) (.app y wrapped))))

private theorem idKind : HasKind d Q005.polyId .star := .all (.arr (.var rfl) (.var rfl))

/-- x retains a fixed codomain; y can accept inputs at different types. -/
theorem wrappedFixedCodomain :
    let p := Q005.polyId
    let x := Ty.arr p p
    let y := Ty.all .star (.arr (.var 0) p)
    HasType [] [] wrappedArgument (.arr x (.arr y p)) := by
  intro p xt yt
  have kp : HasKind [] p .star := idKind
  have kx := kp.arr kp
  have ky : HasKind [] yt .star := .all (.arr (.var rfl) idKind)
  have x : HasType [] [yt,xt] (.var 1) xt := .var rfl kx
  have y : HasType [] [yt,xt] (.var 0) yt := .var rfl ky
  have head : HasType [] [yt,xt] (.app (.var 0) (.var 1)) p := .app (.inst y kx) x
  have w : HasType [] [yt,xt] (.lam (.var 2)) (.arr p xt) := .lam kp (.var rfl kx)
  exact .lam kx (.lam ky (.app (.inst head kp) (.app x (.app (.inst y (kp.arr kx)) w))))

/-- y retains a fixed input; x specializes its polymorphic identity type. -/
theorem wrappedFixedDomain :
    let p := Q005.polyId
    let common := Ty.arr p p
    let yt := Ty.arr common p
    HasType [] [] wrappedArgument (.arr p (.arr yt p)) := by
  intro p common yt
  have kp : HasKind [] p .star := idKind
  have ky := (kp.arr kp).arr kp
  have x : HasType [] [yt,p] (.var 1) p := .var rfl kp
  have y : HasType [] [yt,p] (.var 0) yt := .var rfl ky
  have head : HasType [] [yt,p] (.app (.var 0) (.var 1)) p := .app y (.inst x kp)
  have w : HasType [] [yt,p] (.lam (.var 2)) common := .lam kp (.var rfl kp)
  exact .lam kp (.lam ky (.app (.inst head kp) (.app (.inst x kp) (.app y w))))

end Problem5.Work.Q005Mixed
