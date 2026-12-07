import Problem5.Work.Q109Separation
import Problem5.Work.Q109UnequalGaps
import Problem5.Work.Q039LinearExpansion

namespace Problem5.Work.Q117RebindingOmega

open Omega
open Q039LinearExpansion (nodes)

abbrev constructorKind : Omega.Kind := .arr .star .star

/-- The closed bottom-like result used as the constant constructor value. -/
abbrev base : Omega.Ty := .all .star (.var 0)

/-- G(T) = forall X. X -> T X. -/
def gTy (t : Omega.Ty) : Omega.Ty :=
  .all .star (.arr (.var 0) ((t.rename Nat.succ).app (.var 0)))

/-- H(T) = forall Y. Y -> T (base -> T (T Y)). -/
def hTy (t : Omega.Ty) : Omega.Ty :=
  .all .star (.arr (.var 0)
    ((t.rename Nat.succ).app
      (.arr base ((t.rename Nat.succ).app
        ((t.rename Nat.succ).app (.var 0))))))

/-- F = forall T. G(T) -> H(T). -/
abbrev fTy : Omega.Ty :=
  .all constructorKind (.arr (gTy (.var 0)) (hTy (.var 0)))

abbrev identityConstructor : Omega.Ty := .abs .star (.var 0)
abbrev constantConstructor : Omega.Ty := .abs .star base
abbrev identityType : Omega.Ty := .all .star (.arr (.var 0) (.var 0))
abbrev constantType : Omega.Ty := .all .star (.arr (.var 0) base)
abbrev aTy : Omega.Ty := .arr (hTy identityConstructor) constantType

def callback : Term := .lam (.lam Q109UnequalGaps.gapBody)

def innerBody : Term :=
  .app (.var 0)
    (.app (.var 0)
      (.app (.var 1) (.app (.var 0) Term.identity)))

/-- m₀ = lambda a. (lambda f. f (f (a (f I)))) F. -/
def subject : Term := .lam (.app (.lam innerBody) callback)

theorem subject_size : nodes subject = 23 := by rfl

private theorem kindShift (h : HasKind d t k) :
    HasKind (j :: d) (t.rename Nat.succ) k :=
  Q001Basis.kindRen h (fun _ _ e => e)

private theorem baseKind : HasKind d base .star := by
  apply HasKind.all
  exact .var rfl

private theorem gKind (kt : HasKind d t constructorKind) :
    HasKind d (gTy t) .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact .var rfl
  · exact .app (kindShift kt) (.var rfl)

private theorem hKind (kt : HasKind d t constructorKind) :
    HasKind d (hTy t) .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact .var rfl
  · apply HasKind.app (kindShift kt)
    apply HasKind.arr
    · exact baseKind
    · apply HasKind.app (kindShift kt)
      exact .app (kindShift kt) (.var rfl)

private theorem fKind : HasKind d fTy .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact gKind (.var rfl)
  · exact hKind (.var rfl)

private theorem identityConstructorKind : HasKind d identityConstructor constructorKind := by
  apply HasKind.abs
  exact .var rfl

private theorem constantConstructorKind : HasKind d constantConstructor constructorKind := by
  apply HasKind.abs
  exact baseKind

private theorem identityAt : HasType d g Term.identity identityType := by
  apply HasType.gen
  apply HasType.lam
  · exact .var rfl
  · exact .var rfl (.var rfl)

private theorem gIdentityConv :
    Conv (gTy identityConstructor) identityType := by
  apply Conv.all
  apply Conv.arr
  · exact .refl
  · exact .beta

private theorem gConstantConv :
    Conv (gTy constantConstructor) constantType := by
  apply Conv.all
  apply Conv.arr
  · exact .refl
  · exact .beta

private theorem hConstantConv :
    Conv (hTy constantConstructor) constantType := by
  apply Conv.all
  apply Conv.arr
  · exact .refl
  · exact .beta

private theorem identityTypeKind : HasKind d identityType .star := by
  apply HasKind.all
  apply HasKind.arr <;> exact .var rfl

private theorem constantTypeKind : HasKind d constantType .star := by
  apply HasKind.all
  apply HasKind.arr
  · exact .var rfl
  · exact baseKind

private theorem aKind : HasKind d aTy .star := by
  apply HasKind.arr
  · exact hKind (identityConstructorKind)
  · exact constantTypeKind

private theorem fAt (kt : HasKind d t constructorKind) :
    HasType d (fTy :: g) (.var 0) (gTy t |>.arr (hTy t)) := by
  have f : HasType d (fTy :: g) (.var 0) fTy := .var rfl fKind
  exact f.inst kt

private theorem callbackAt : HasType d g callback fTy := by
  apply HasType.gen
  have kt : HasKind (constructorKind :: d) (.var 0) constructorKind := .var rfl
  apply HasType.lam (gKind kt)
  apply HasType.gen
  have kt' : HasKind (.star :: constructorKind :: d) (.var 1) constructorKind := .var rfl
  apply HasType.lam
  · exact .var rfl
  · let argTy : Omega.Ty :=
      Omega.Ty.arr base
        (Omega.Ty.app (Omega.Ty.rename Nat.succ (Omega.Ty.var 0))
          (Omega.Ty.app (Omega.Ty.rename Nat.succ (Omega.Ty.var 0))
            (Omega.Ty.var 0)))
    change HasType _ _ _
      (Omega.Ty.app (Omega.Ty.rename Nat.succ (Omega.Ty.var 0)) argTy)
    apply HasType.app (a := argTy)
    · have g0 : HasType (Kind.star :: constructorKind :: d)
          (Omega.Ty.var 0 ::
            List.map (Omega.Ty.rename Nat.succ)
              (gTy (Omega.Ty.var 0) :: List.map (Omega.Ty.rename Nat.succ) g))
          (Term.var 1) ((gTy (Omega.Ty.var 0)).rename Nat.succ) := by
        exact .var rfl (kindShift (gKind kt))
      have karg : HasKind (Kind.star :: constructorKind :: d) argTy .star := by
        apply HasKind.arr
        · exact baseKind
        · apply HasKind.app kt'
          apply HasKind.app kt'
          exact .var rfl
      exact g0.inst karg
    · apply HasType.lam baseKind
      let resultTy : Omega.Ty :=
        (Omega.Ty.rename Nat.succ (Omega.Ty.var 0)).app (Omega.Ty.var 0)
      apply HasType.app (a := resultTy)
      · have g0 : HasType (Kind.star :: constructorKind :: d)
            (base :: Omega.Ty.var 0 ::
              List.map (Omega.Ty.rename Nat.succ)
                (gTy (Omega.Ty.var 0) :: List.map (Omega.Ty.rename Nat.succ) g))
            (Term.var 2) ((gTy (Omega.Ty.var 0)).rename Nat.succ) := by
          exact .var (by simp) (kindShift (gKind kt))
        have kres : HasKind (Kind.star :: constructorKind :: d) resultTy .star := by
          apply HasKind.app kt'
          exact .var rfl
        exact g0.inst kres
      · have g0 : HasType (Kind.star :: constructorKind :: d)
            (base :: Omega.Ty.var 0 ::
              List.map (Omega.Ty.rename Nat.succ)
                (gTy (Omega.Ty.var 0) :: List.map (Omega.Ty.rename Nat.succ) g))
            (Term.var 2) ((gTy (Omega.Ty.var 0)).rename Nat.succ) := by
          exact .var (by simp) (kindShift (gKind kt))
        have ky : HasKind (Kind.star :: constructorKind :: d)
            (Omega.Ty.var 0) .star := .var (by simp)
        have y : HasType (Kind.star :: constructorKind :: d)
            (base :: Omega.Ty.var 0 ::
              List.map (Omega.Ty.rename Nat.succ)
                (gTy (Omega.Ty.var 0) :: List.map (Omega.Ty.rename Nat.succ) g))
            (Term.var 1) (Omega.Ty.var 0) :=
          .var (by simp) (.var (by simp))
        exact .app (g0.inst ky) y

private theorem innerAt :
    HasType d (fTy :: aTy :: g) innerBody constantType := by
  have f : HasType d (fTy :: aTy :: g) (Term.var 0) fTy :=
    .var rfl fKind
  have a : HasType d (fTy :: aTy :: g) (Term.var 1) aTy :=
    .var (by simp) (aKind)
  have i : HasType d (fTy :: aTy :: g) Term.identity identityType :=
    identityAt
  have gi : HasType d (fTy :: aTy :: g) Term.identity
      (gTy identityConstructor) :=
    .conv i (.sym gIdentityConv) (gKind identityConstructorKind)
  have fiF : HasType d (fTy :: aTy :: g) (Term.var 0)
      (.arr (gTy identityConstructor) (hTy identityConstructor)) :=
    f.inst identityConstructorKind
  have fi : HasType d (fTy :: aTy :: g)
      (.app (Term.var 0) Term.identity) (hTy identityConstructor) :=
    .app fiF gi
  have afi : HasType d (fTy :: aTy :: g)
      (.app (Term.var 1) (.app (Term.var 0) Term.identity)) constantType :=
    .app a fi
  have fcF : HasType d (fTy :: aTy :: g) (Term.var 0)
      (.arr (gTy constantConstructor) (hTy constantConstructor)) :=
    f.inst constantConstructorKind
  have fcArg : HasType d (fTy :: aTy :: g)
      (.app (Term.var 1) (.app (Term.var 0) Term.identity))
      (gTy constantConstructor) :=
    .conv afi (.sym gConstantConv) (gKind constantConstructorKind)
  have fca : HasType d (fTy :: aTy :: g)
      (.app (Term.var 0)
        (.app (Term.var 1) (.app (Term.var 0) Term.identity)))
      (hTy constantConstructor) :=
    .app fcF fcArg
  have fcaC : HasType d (fTy :: aTy :: g)
      (.app (Term.var 0)
        (.app (Term.var 1) (.app (Term.var 0) Term.identity))) constantType :=
    .conv fca hConstantConv constantTypeKind
  have fcArg2 : HasType d (fTy :: aTy :: g)
      (.app (Term.var 0)
        (.app (Term.var 1) (.app (Term.var 0) Term.identity)))
      (gTy constantConstructor) :=
    .conv fcaC (.sym gConstantConv) (gKind constantConstructorKind)
  have inner : HasType d (fTy :: aTy :: g) innerBody constantType := by
    exact .conv (.app fcF fcArg2) hConstantConv constantTypeKind
  exact inner

theorem typable : Omega.Typable subject := by
  refine ⟨[], [], .arr aTy constantType, ?_, ?_⟩
  · intro t h
    cases h
  · apply HasType.lam
    · exact aKind
    · apply HasType.app (a := fTy)
      · apply HasType.lam
        · exact fKind
        · exact innerAt
      · exact callbackAt

end Problem5.Work.Q117RebindingOmega
