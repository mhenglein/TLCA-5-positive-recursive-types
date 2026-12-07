import Problem5.Work.Q117RebindingOmega

namespace Problem5.Work.Q119Captured
open Omega
open Q117RebindingOmega (base gTy constructorKind identityConstructor identityType)

inductive Use where
  | single
  | double
  | feed
  deriving DecidableEq, Repr

/-- The callback closes over a in the surrounding context. -/
def callback : Use → Term
  | .single => .lam (.app (.var 0) (.lam (.app (.var 1) (.var 2))))
  | .double => .lam (.app (.var 0) (.lam (.app (.var 1) (.app (.var 1) (.var 2)))))
  | .feed => .lam (.app (.var 0) (.lam (.app (.var 1) (.app (.var 2) (.var 1)))))

def subject (use : Use) : Term :=
  .lam (.app (.lam (.app (.var 0) (.lam (.app (.var 1) Term.identity)))) (callback use))

private abbrev answer : Ty := .arr base base
private abbrev constant : Ty := .abs .star answer

private def result (use : Use) (t : Ty) : Ty :=
  match use with
  | .single | .feed => .app t (.arr base (.app t base))
  | .double => .app t (.arr base (.app t (.app t base)))

private def scheme (use : Use) : Ty :=
  .all constructorKind (.arr (gTy (.var 0)) (result use (.var 0)))

private theorem baseKind : HasKind d base .star := .all (.var rfl)
private theorem answerKind : HasKind d answer .star := .arr baseKind baseKind

private theorem gKind (kt : HasKind d t constructorKind) : HasKind d (gTy t) .star :=
  .all (.arr (.var rfl) (.app (Q001Basis.kindRen kt (fun _ _ h => h)) (.var rfl)))

private theorem resultKind (use : Use) (kt : HasKind d t constructorKind) :
    HasKind d (result use t) .star := by
  cases use with
  | single | feed => exact .app kt (.arr baseKind (.app kt baseKind))
  | double => exact .app kt (.arr baseKind (.app kt (.app kt baseKind)))

private theorem schemeKind (use : Use) : HasKind d (scheme use) .star :=
  .all (.arr (gKind (.var rfl)) (resultKind use (.var rfl)))

private theorem callbackAt (use : Use) : HasType [] [base] (callback use) (scheme use) := by
  have kt : HasKind [constructorKind] (.var 0) constructorKind := .var rfl
  let outer := [gTy (.var 0), base]
  let inner := base :: outer
  have a : HasType [constructorKind] inner (.var 2) base := .var rfl baseKind
  have g : HasType [constructorKind] inner (.var 1) (gTy (.var 0)) := .var rfl (gKind kt)
  have gOuter : HasType [constructorKind] outer (.var 0) (gTy (.var 0)) := .var rfl (gKind kt)
  have ga : HasType [constructorKind] inner (.app (.var 1) (.var 2)) (.app (.var 0) base) :=
    .app (g.inst baseKind) a
  have ag : HasType [constructorKind] inner (.app (.var 2) (.var 1)) base :=
    .app (a.inst (.arr (gKind kt) baseKind)) g
  cases use <;> apply HasType.gen <;> apply HasType.lam (gKind kt)
  · exact .app (gOuter.inst (.arr baseKind (.app kt baseKind))) (.lam baseKind ga)
  · exact .app (gOuter.inst (.arr baseKind (.app kt (.app kt baseKind))))
      (.lam baseKind (.app (g.inst (.app kt baseKind)) ga))
  · exact .app (gOuter.inst (.arr baseKind (.app kt baseKind)))
      (.lam baseKind (.app (g.inst baseKind) ag))

private theorem instanceAt (use : Use) (fAt : HasType d g f (scheme use))
    (kt : HasKind d t constructorKind) : HasType d g f (.arr (gTy t) (result use t)) := by
  cases use <;> exact fAt.inst kt

private theorem identityCall (use : Use) (fAt : HasType d g f (scheme use)) :
    HasType d g (.app f Term.identity) answer := by
  have kt : HasKind d identityConstructor constructorKind := .abs (.var rfl)
  have idAt : HasType d g Term.identity identityType :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have dom : Conv (gTy identityConstructor) identityType := .all (.arr .refl .beta)
  have cod : Conv (result use identityConstructor) answer := by
    cases use with
    | single | feed => exact .trans .beta (.arr .refl .beta)
    | double => exact .trans .beta (.arr .refl (.trans .beta .beta))
  exact .conv (.app (instanceAt use fAt kt) (.conv idAt dom.sym (gKind kt))) cod answerKind

/-- One common scheme supplies both calls in each of the three raw subjects. -/
theorem typable (use : Use) : Omega.Typable (subject use) := by
  refine ⟨[], [], .arr base answer, by simp, .lam baseKind (.app (.lam (schemeKind use) ?_) (callbackAt use))⟩
  have hf : HasType [] [scheme use, base] (.var 0) (scheme use) := .var rfl (schemeKind use)
  have kc : HasKind [] constant constructorKind := .abs answerKind
  have body : HasType [] [scheme use, base] (.lam (.app (.var 1) Term.identity))
      (.all .star (.arr (.var 0) answer)) := by
    apply HasType.gen
    apply HasType.lam (.var rfl)
    apply identityCall use
    cases use <;> exact .var rfl (schemeKind _)
  have dom : Conv (gTy constant) (.all .star (.arr (.var 0) answer)) := .all (.arr .refl .beta)
  have cod : Conv (result use constant) answer := by cases use <;> exact .beta
  exact .conv (.app (instanceAt use hf kc) (.conv body dom.sym (gKind kc))) cod answerKind

end Problem5.Work.Q119Captured
