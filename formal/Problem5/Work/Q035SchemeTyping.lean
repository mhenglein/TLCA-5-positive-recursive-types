import Problem5.Omega

namespace Problem5.Work.Q035SchemeTyping

open Problem5.Omega

/-!
  This module types the first residual size-17 operand from Q035 on the
  original literal subject `L V`, including the redex.  The key supplied
  terms are typed by their ordinary Curry System F schemes:

  * `I = λx.x` has `∀X. X → X`;
  * `K = λp q.p` has `∀X Y. X → Y → X`.

  The duplicating argument `λc.c (c b)` uses two independent instantiations
  of the same `K`-scheme declaration for `c`.  No source reduction or
  recursive-type fact is used here.
-/

private abbrev polyId : Ty :=
  .all .star (.arr (.var 0) (.var 0))

private abbrev polyK : Ty :=
  .all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))

private abbrev base : Ty := polyId
private abbrev duplicateBody : Ty := .arr base (.arr base base)
private abbrev duplicateType : Ty := .arr polyK duplicateBody
private abbrev resultType : Ty := .arr base (.arr base (.arr base base))
private abbrev residualType : Ty := .arr polyId resultType

private theorem polyIdKind : HasKind d polyId .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem polyKKind : HasKind d polyK .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem ordinaryK (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasType d g Term.kestrel (.arr a (.arr b a)) :=
  .lam ka (.lam kb (.var rfl ka))

theorem kestrelScheme :
    HasType d g Term.kestrel polyK :=
  .gen (.gen (ordinaryK (.var rfl) (.var rfl)))

def duplicate : Term :=
  .lam (.app (.var 0) (.app (.var 0) (.var 1)))

private theorem duplicateTyping :
    HasType d [base, base, polyId] duplicate duplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have c : HasType d [polyK, base, base, polyId] (.var 0) polyK :=
    .var rfl kc
  have b : HasType d [polyK, base, base, polyId] (.var 1) base :=
    .var rfl kb
  have cAt : HasType d [polyK, base, base, polyId] (.var 0)
      (.arr base (.arr base base)) :=
    .inst (.inst c kb) kb
  have inner : HasType d [polyK, base, base, polyId]
      (.app (.var 0) (.var 1)) (.arr base base) :=
    .app cAt b
  have cAtOuter : HasType d [polyK, base, base, polyId] (.var 0)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst c (kb.arr kb)) kb
  have outer : HasType d [polyK, base, base, polyId]
      (.app (.var 0) (.app (.var 0) (.var 1))) duplicateBody :=
    .app cAtOuter inner
  exact .lam kc outer

def residual : Term :=
  .lam (.lam (.lam
    (.app
      (.app
        (.app (.var 2) duplicate)
        Term.kestrel)
      (.var 1))))

private theorem residualTyping :
    HasType [] [] residual residualType := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] duplicateType .star :=
    polyKKind.arr (kb.arr (kb.arr kb))
  let ctx := [base, base, polyId]
  have f : HasType [] ctx duplicate duplicateType := by
    exact duplicateTyping
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 2) polyId := .var rfl kz
  have a : HasType [] ctx (.var 1) base := .var rfl kb
  have zAt : HasType [] ctx (.var 2) (.arr duplicateType duplicateType) :=
    .inst z kf
  have zf : HasType [] ctx (.app (.var 2) duplicate) duplicateType :=
    .app zAt f
  have zfk : HasType [] ctx
      (.app (.app (.var 2) duplicate) Term.kestrel) duplicateBody :=
    .app zf k
  have body : HasType [] ctx
      (.app (.app (.app (.var 2) duplicate) Term.kestrel) (.var 1))
      (.arr base base) :=
    .app zfk a
  exact .lam kz (.lam kb (.lam kb body))

def observer : Term := .lam (.app (.var 0) Term.identity)
def subject : Term := .app observer residual

private theorem observerTyping :
    HasType [] [] observer (.arr residualType resultType) := by
  have kb : HasKind [] base .star := polyIdKind
  have kr : HasKind [] resultType .star :=
    kb.arr (kb.arr (kb.arr kb))
  have kt : HasKind [] residualType .star := polyIdKind.arr kr
  have k : HasType [] [residualType] (.var 0) residualType :=
    .var rfl kt
  have i : HasType [] [residualType] Term.identity polyId := by
    exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact .lam kt (.app k i)

theorem subjectFomega : Omega.Typable subject := by
  exact ⟨[], [], resultType, by simp, .app observerTyping residualTyping⟩

end Problem5.Work.Q035SchemeTyping
