import Problem5.Work.Q018SharedInterface
import Problem5.Work.Q038SourceSemantics

namespace Problem5.Work.Q093ForceTwo

open Q010 (numeral iterTerm)
open Q018SharedInterface (observer)
open Q038SourceSemantics (Value Site RawLaws arrow arrowInj)

/-- Under c, s and k (nearest), retain the observed, original and iterated values. -/
def fields (m : Nat) : Term :=
  .app (.app (.app (.var 0) (.app observer (.var 1))) (.app (.var 2) (.var 1)))
    (.app (.var 2) (.app (numeral m) (.var 1)))

/-- (λc.(λs.λk.k (O s) (c s) (c (m s))) q) I. -/
def subject (q m : Nat) : Term :=
  .app (.lam (.app (.lam (.lam (fields m))) (numeral q))) Term.identity

private abbrev innerSite (s : Site (fields m)) : Site (subject q m) :=
  .fn (.body (.fn (.body (.body s))))
abbrev seedSite : Site (subject q m) := .fn (.body (.arg .result))
abbrev observerSite : Site (subject q m) := innerSite (.fn (.fn (.arg (.fn .result))))
abbrev stepSite : Site (subject q m) := innerSite (.arg (.arg (.fn .result)))

/-- Every actual source assignment ties all three designated values to one interface.
    The equation is forced by the two uses of c even before its identity value is inspected. -/
theorem sourceForces {v : Site (subject q m) → Value} (h : RawLaws g (subject q m) v) :
    ∃ a b, v observerSite = arrow a b ∧ v seedSite = a ∧ v stepSite = arrow a a := by
  have bind := h.2.1.2
  have sFun := bind.2.1
  have sEq := (arrowInj (bind.1.symm.trans sFun.1)).1
  have all := sFun.2.2
  have obs := all.2.1.2.1.2.2
  have left := all.2.1.2.2
  have right := all.2.2
  have step := right.2.2
  have c₁ := Option.some.inj left.2.1
  have c₂ := Option.some.inj right.2.1
  have eqArgs := (arrowInj ((c₁.trans left.1).symm.trans (c₂.trans right.1))).1
  have a₁ := Option.some.inj obs.2.2
  have a₂ := Option.some.inj left.2.2
  have a₃ := Option.some.inj step.2.2
  refine ⟨v seedSite,v (innerSite (.fn (.fn (.arg .result)))),?_,rfl,?_⟩
  · exact obs.1.trans (congrArg (fun x => arrow x _) (a₁.symm.trans sEq.symm))
  · apply step.1.trans
    rw [a₃.symm,eqArgs.symm,a₂.symm,sEq.symm]

section PositiveSource
open Positive
private abbrev E := Ty.arr Q012.stream Q012.stream
private abbrev N := Ty.arr E E
private abbrev O := Ty.arr Q012.atom E
private abbrev collect := Ty.arr O (.arr N (.arr N Q012.atom))

theorem positive (q m : Nat) : HasType [] (subject q m) (.arr collect Q012.atom) := by
  have obs : HasType [collect,N,.arr N N] observer (.arr N O) :=
    .lam rfl (Q089Rechoose.useSourceIn (.var rfl rfl))
  have s : HasType [collect,N,.arr N N] (.var 1) N := .var rfl rfl
  have c : HasType [collect,N,.arr N N] (.var 2) (.arr N N) := .var rfl rfl
  have last := HasType.app c (HasType.app (Q018SharedInterface.numeralAt E rfl m) s)
  exact .app (.lam rfl (.app (.lam rfl (.lam rfl (.app (.app
    (.app (.var rfl rfl) (.app obs s)) (.app c s)) last))) (Q018SharedInterface.numeralAt Q012.stream rfl q)))
    (.lam rfl (.var rfl rfl))
end PositiveSource

section Target
open Omega
open Q055PushPeel (D)
open Q089Numeral (constantMethod common forgetCount)

private theorem idKind : HasKind d D .star := .all (.arr (.var rfl) (.var rfl))
private theorem countAt (h : HasKind d a .star) (m : Nat) :
    HasType d g (numeral m) (.arr (.arr a a) (.arr a a)) := by
  apply HasType.lam (.arr h h)
  apply HasType.lam h
  induction m with
  | zero => exact .var rfl h
  | succ m ih => exact .app (.var rfl (.arr h h)) ih

/-- One declaration for the shared seed handles O, ordinary use, and the argument to
    the step numeral. The identity c keeps both of its actual output fields. -/
theorem target (q m : Nat) : Omega.Typable (subject q m) := by
  obtain ⟨b,obs⟩ := Q018SharedInterface.observerFor q
  let n := common q
  let a := Ty.arr constantMethod constantMethod
  let collect := Ty.arr b (.arr n (.arr a D))
  have kb : HasKind [] b .star := by cases Q012.resultKind (obs []) with | arr _ k => exact k
  have kn := Q012.resultKind (Q089Numeral.numeralCommon (d := []) (g := []) q)
  have km : HasKind [] constantMethod .star := .all (.all (.arr idKind idKind))
  have ka : HasKind [] a .star := .arr km km
  have kc : HasKind [] collect .star := .arr kb (.arr kn (.arr ka idKind))
  let env := [collect,n,D]
  have s : HasType [] env (.var 1) n := .var rfl kn
  have c : HasType [] env (.var 2) D := .var rfl idKind
  have lhs := HasType.app (obs env) s
  have mid := HasType.app (c.inst kn) s
  have rhs := HasType.app (c.inst ka) (.app (countAt km m) (forgetCount s))
  have body : HasType [] env (fields m) D := .app (.app (.app (.var rfl kc) lhs) mid) rhs
  exact ⟨[],[],_,by simp,.app (.lam idKind (.app (.lam kn (.lam kc body)) (Q089Numeral.numeralCommon q)))
    (.gen (.lam (.var rfl) (.var rfl (.var rfl))))⟩
/-- The three forced source equations cannot be transported to a joint assignment
    of Fω types to these same three raw terms once both counts are at least two. -/
theorem noTargetSharing (hq : 2 ≤ q) (hm : 2 ≤ m) :
    ¬ ∃ (d : List Kind) (g : List Ty) (a b : Ty), Q015Reduction.Good d g ∧
      HasType d g observer (.arr a b) ∧ HasType d g (numeral q) a ∧
      HasType d g (numeral m) (.arr a a) := by
  rintro ⟨_,_,_,_,good,obs,seed,step⟩
  exact Q018SharedInterface.noPowerInterface hq hm good obs seed step

end Target

end Problem5.Work.Q093ForceTwo
