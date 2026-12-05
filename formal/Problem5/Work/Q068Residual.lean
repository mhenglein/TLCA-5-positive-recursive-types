import Problem5.Work.Q052KDomain
import Problem5.Work.Q043ConsumerSets

namespace Problem5.Work.Q068Residual

open Problem5 Omega
open Q001Basis Q052KDomain

/-! A small positive, nonnormal two-conflict control.

    M = λa b. (λx. x (x (x a))) (λu v. u)

    The redex binder is used three times and its non-variable argument is K.
    The graph experiment in `research/work/Q068/residual/check.py` gives two
    relational conflicts and the link 5 → 6 at output distance zero. -/

def candidate : Term :=
  .lam (.lam (.app
    (.lam (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 2)))))
    (.lam (.lam (.var 1)))))

private def t0 : Positive.Ty := .var 5
private def t1 : Positive.Ty := .var 0
private def t2 : Positive.Ty := .arr t0 t1
private def t3 : Positive.Ty := .mu t2
private def t4 : Positive.Ty := .arr t3 t3
private def t5 : Positive.Ty := .var 6
private def t6 : Positive.Ty := .arr t5 t1
private def t7 : Positive.Ty := .mu t6
private def t8 : Positive.Ty := .arr t7 t7
private def t9 : Positive.Ty := .mu t8
private def t10 : Positive.Ty := .arr t9 t3
private def t11 : Positive.Ty := .var 4
private def t12 : Positive.Ty := .arr t11 t1
private def t13 : Positive.Ty := .var 1
private def t14 : Positive.Ty := .arr t13 t3
private def t15 : Positive.Ty := .var 2
private def t16 : Positive.Ty := .arr t15 t7
private def t17 : Positive.Ty := .mu t16
private def t18 : Positive.Ty := .arr t3 t17
private def t19 : Positive.Ty := .mu t18

theorem sourcePositive : Positive.HasType [] candidate t19 := by
  exact (.fold (b := t18) rfl (.lam rfl (.fold (b := t14) rfl (.lam rfl
    (.app (.unfold (b := t10)
      (.fold (b := t10) rfl (.lam rfl
        (.app (.unfold (b := t4) (.var rfl rfl))
          (.app (.unfold (b := t4) (.var rfl rfl))
            (.app (.unfold (b := t4) (.var rfl rfl)) (.var rfl rfl)))))))
      (.fold (b := t4) rfl (.lam rfl
        (.fold (b := t12) rfl (.lam rfl (.var rfl rfl))))))))))

abbrev pTy : Ty := .all .star (.arr (.var 0) (.var 0))
abbrev kTy : Ty := .all .star (.all .star
  (.arr (.var 1) (.arr (.var 0) (.var 1))))
abbrev q1 : Ty := .arr pTy pTy
abbrev q2 : Ty := .arr pTy q1
abbrev q3 : Ty := .arr pTy q2

private theorem kp : HasKind [] pTy .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kk : HasKind [] kTy .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem kpF : Q043ConsumerSets.Proper [] pTy :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kkF : Q043ConsumerSets.Proper [] kTy :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

/- The same raw term has a strict System F typing.  The three uses of x
   instantiate its K scheme at P, P→P and P→(P→P), respectively. -/
theorem targetSystemF : Q043ConsumerSets.SystemF [] [] candidate
    (.arr pTy (.arr pTy q3)) := by
  have x0 : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0) kTy :=
    .var rfl kkF
  have a0 : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 2) pTy :=
    .var rfl kpF
  have x1f : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0) (.arr pTy q1) :=
    .inst (.inst x0 kpF) kpF
  have x1 : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy]
      (.app (.var 0) (.var 2)) q1 := .app x1f a0
  have x0q1 : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0)
      (.all .star (.arr q1 (.arr (.var 0) q1))) := by
    have h := Q043ConsumerSets.SystemF.inst x0
      (show Q043ConsumerSets.Proper [] q1 from .arr kpF kpF)
    change Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0)
      (.all .star (.arr q1 (.arr (.var 0) q1))) at h
    exact h
  have x2f : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0) (.arr q1 q2) :=
    .inst x0q1 kpF
  have x2 : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy]
      (.app (.var 0) (.app (.var 0) (.var 2))) q2 := .app x2f x1
  have x0q2 : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0)
      (.all .star (.arr q2 (.arr (.var 0) q2))) := by
    have h := Q043ConsumerSets.SystemF.inst x0
      (show Q043ConsumerSets.Proper [] q2 from .arr kpF (.arr kpF kpF))
    change Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0)
      (.all .star (.arr q2 (.arr (.var 0) q2))) at h
    exact h
  have x3f : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy] (.var 0) (.arr q2 q3) :=
    .inst x0q2 kpF
  have x3 : Q043ConsumerSets.SystemF [] [kTy,pTy,pTy]
      (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 2)))) q3 := .app x3f x2
  have redex : Q043ConsumerSets.SystemF [] [pTy,pTy]
      (.lam (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 2)))))
      (.arr kTy q3) := .lam kkF x3
  have kctx : Q043ConsumerSets.SystemF [] [pTy,pTy] Term.kestrel kTy := by
    exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))
  have body : Q043ConsumerSets.SystemF [] [pTy,pTy]
      (.app (.lam (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 2)))))
        (.lam (.lam (.var 1)))) q3 := .app redex kctx
  exact .lam kpF (.lam kpF body)

theorem targetTyping : HasType [] [] candidate (.arr pTy (.arr pTy q3)) :=
  Q043ConsumerSets.embed targetSystemF

theorem targetTypable : Omega.Typable candidate :=
  ⟨[], [], _, by simp, targetTyping⟩

end Problem5.Work.Q068Residual
