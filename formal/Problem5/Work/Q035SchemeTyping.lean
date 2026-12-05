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

private theorem identityTyping :
    HasType d g Term.identity polyId :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem observerApply (t : Ty) (kt : HasKind d t .star)
    (v : Term) (hv : HasType d g v (.arr polyId t)) :
    HasType d g (.app observer v) t := by
  have kpoly : HasKind d polyId .star := polyIdKind
  have ktype : HasKind d (.arr polyId t) .star := kpoly.arr kt
  have k : HasType d ((.arr polyId t) :: g) (.var 0) (.arr polyId t) :=
    .var rfl ktype
  have i : HasType d ((.arr polyId t) :: g) Term.identity polyId :=
    identityTyping
  have obs : HasType d g observer (.arr (.arr polyId t) t) :=
    .lam ktype (.app k i)
  exact .app obs hv

theorem subjectFomega : Omega.Typable subject := by
  exact ⟨[], [], resultType, by simp, .app observerTyping residualTyping⟩

/-! S17-02: exchange the two ordinary arguments of S17-01. -/

def duplicateA : Term :=
  .lam (.app (.var 0) (.app (.var 0) (.var 2)))

private theorem duplicateATyping :
    HasType d [base, base, polyId] duplicateA duplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have c : HasType d [polyK, base, base, polyId] (.var 0) polyK :=
    .var rfl kc
  have a : HasType d [polyK, base, base, polyId] (.var 2) base :=
    .var rfl kb
  have cAt : HasType d [polyK, base, base, polyId] (.var 0)
      (.arr base (.arr base base)) :=
    .inst (.inst c kb) kb
  have inner : HasType d [polyK, base, base, polyId]
      (.app (.var 0) (.var 2)) (.arr base base) :=
    .app cAt a
  have cAtOuter : HasType d [polyK, base, base, polyId] (.var 0)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst c (kb.arr kb)) kb
  have outer : HasType d [polyK, base, base, polyId]
      (.app (.var 0) (.app (.var 0) (.var 2))) duplicateBody :=
    .app cAtOuter inner
  exact .lam kc outer

def residual02 : Term :=
  .lam (.lam (.lam
    (.app
      (.app
        (.app (.var 2) duplicateA)
        Term.kestrel)
      (.var 0))))

theorem residual02Fomega : Omega.Typable (.app observer residual02) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] duplicateType .star :=
    polyKKind.arr (kb.arr (kb.arr kb))
  let ctx := [base, base, polyId]
  have f : HasType [] ctx duplicateA duplicateType := duplicateATyping
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 2) polyId := .var rfl kz
  have b : HasType [] ctx (.var 0) base := .var rfl kb
  have zAt : HasType [] ctx (.var 2) (.arr duplicateType duplicateType) :=
    .inst z kf
  have zf : HasType [] ctx (.app (.var 2) duplicateA) duplicateType :=
    .app zAt f
  have zfk : HasType [] ctx
      (.app (.app (.var 2) duplicateA) Term.kestrel) duplicateBody :=
    .app zf k
  have body : HasType [] ctx
      (.app (.app (.app (.var 2) duplicateA) Term.kestrel) (.var 0))
      (.arr base base) :=
    .app zfk b
  have v : HasType [] [] residual02 residualType :=
    .lam kz (.lam kb (.lam kb body))
  exact ⟨[], [], resultType, by simp,
    observerApply resultType (kb.arr (kb.arr (kb.arr kb))) residual02 v⟩

/-! S17-07 and S17-08: the final ordinary argument is consumed inside the
    first supplied function rather than after the outer K client. -/

private abbrev applyDuplicateType : Ty := .arr polyK (.arr base base)

def duplicateApplyB : Term :=
  .lam (.app
    (.app (.var 0) (.app (.var 0) (.var 1)))
    (.var 2))

private theorem duplicateApplyBTyping :
    HasType d [base, base, polyId] duplicateApplyB applyDuplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have c : HasType d [polyK, base, base, polyId] (.var 0) polyK :=
    .var rfl kc
  have b : HasType d [polyK, base, base, polyId] (.var 1) base :=
    .var rfl kb
  have a : HasType d [polyK, base, base, polyId] (.var 2) base :=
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
  have doubled : HasType d [polyK, base, base, polyId]
      (.app (.var 0) (.app (.var 0) (.var 1))) duplicateBody :=
    .app cAtOuter inner
  have applied : HasType d [polyK, base, base, polyId]
      (.app (.app (.var 0) (.app (.var 0) (.var 1))) (.var 2))
      (.arr base base) :=
    .app doubled a
  exact .lam kc applied

def residual07 : Term :=
  .lam (.lam (.lam
    (.app
      (.app (.var 2) duplicateApplyB)
      Term.kestrel)))

theorem residual07Fomega : Omega.Typable (.app observer residual07) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] applyDuplicateType .star :=
    polyKKind.arr (kb.arr kb)
  let ctx := [base, base, polyId]
  have f : HasType [] ctx duplicateApplyB applyDuplicateType :=
    duplicateApplyBTyping
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 2) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 2)
      (.arr applyDuplicateType applyDuplicateType) := .inst z kf
  have zf : HasType [] ctx (.app (.var 2) duplicateApplyB)
      applyDuplicateType := .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 2) duplicateApplyB) Term.kestrel)
      (.arr base base) := .app zf k
  have v : HasType [] [] residual07 residualType :=
    .lam kz (.lam kb (.lam kb body))
  exact ⟨[], [], resultType, by simp,
    observerApply resultType (kb.arr (kb.arr (kb.arr kb))) residual07 v⟩

def duplicateApplyA : Term :=
  .lam (.app
    (.app (.var 0) (.app (.var 0) (.var 2)))
    (.var 1))

private theorem duplicateApplyATyping :
    HasType d [base, base, polyId] duplicateApplyA applyDuplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have c : HasType d [polyK, base, base, polyId] (.var 0) polyK :=
    .var rfl kc
  have a : HasType d [polyK, base, base, polyId] (.var 2) base :=
    .var rfl kb
  have b : HasType d [polyK, base, base, polyId] (.var 1) base :=
    .var rfl kb
  have cAt : HasType d [polyK, base, base, polyId] (.var 0)
      (.arr base (.arr base base)) :=
    .inst (.inst c kb) kb
  have inner : HasType d [polyK, base, base, polyId]
      (.app (.var 0) (.var 2)) (.arr base base) :=
    .app cAt a
  have cAtOuter : HasType d [polyK, base, base, polyId] (.var 0)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst c (kb.arr kb)) kb
  have doubled : HasType d [polyK, base, base, polyId]
      (.app (.var 0) (.app (.var 0) (.var 2))) duplicateBody :=
    .app cAtOuter inner
  have applied : HasType d [polyK, base, base, polyId]
      (.app (.app (.var 0) (.app (.var 0) (.var 2))) (.var 1))
      (.arr base base) :=
    .app doubled b
  exact .lam kc applied

def residual08 : Term :=
  .lam (.lam (.lam
    (.app
      (.app (.var 2) duplicateApplyA)
      Term.kestrel)))

theorem residual08Fomega : Omega.Typable (.app observer residual08) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] applyDuplicateType .star :=
    polyKKind.arr (kb.arr kb)
  let ctx := [base, base, polyId]
  have f : HasType [] ctx duplicateApplyA applyDuplicateType :=
    duplicateApplyATyping
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 2) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 2)
      (.arr applyDuplicateType applyDuplicateType) := .inst z kf
  have zf : HasType [] ctx (.app (.var 2) duplicateApplyA)
      applyDuplicateType := .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 2) duplicateApplyA) Term.kestrel)
      (.arr base base) := .app zf k
  have v : HasType [] [] residual08 residualType :=
    .lam kz (.lam kb (.lam kb body))
  exact ⟨[], [], resultType, by simp,
    observerApply resultType (kb.arr (kb.arr (kb.arr kb))) residual08 v⟩

/-! S17-13, S17-17, S17-18, and S17-19 use the same K scheme with one
    fewer or one more literal argument after the outer observer call. -/

private abbrev shortResultType : Ty := .arr base (.arr base base)
private abbrev shortResidualType : Ty := .arr polyId shortResultType

def duplicate13 : Term :=
  .lam (.app (.var 0) (.app (.var 0) (.var 1)))

private theorem duplicate13Typing :
    HasType d [base, polyId] duplicate13 duplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have c : HasType d [polyK, base, polyId] (.var 0) polyK :=
    .var rfl kc
  have a : HasType d [polyK, base, polyId] (.var 1) base :=
    .var rfl kb
  have cAt : HasType d [polyK, base, polyId] (.var 0)
      (.arr base (.arr base base)) :=
    .inst (.inst c kb) kb
  have inner : HasType d [polyK, base, polyId]
      (.app (.var 0) (.var 1)) (.arr base base) :=
    .app cAt a
  have cAtOuter : HasType d [polyK, base, polyId] (.var 0)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst c (kb.arr kb)) kb
  have outer : HasType d [polyK, base, polyId]
      (.app (.var 0) (.app (.var 0) (.var 1))) duplicateBody :=
    .app cAtOuter inner
  exact .lam kc outer

def residual13 : Term :=
  .lam (.lam
    (.app
      (.app
        (.app (.var 1) duplicate13)
        Term.kestrel)
      Term.identity))

theorem residual13Fomega : Omega.Typable (.app observer residual13) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] duplicateType .star :=
    polyKKind.arr (kb.arr (kb.arr kb))
  let ctx := [base, polyId]
  have f : HasType [] ctx duplicate13 duplicateType := duplicate13Typing
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have i : HasType [] ctx Term.identity polyId := identityTyping
  have z : HasType [] ctx (.var 1) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 1)
      (.arr duplicateType duplicateType) := .inst z kf
  have zf : HasType [] ctx (.app (.var 1) duplicate13) duplicateType :=
    .app zAt f
  have zfk : HasType [] ctx
      (.app (.app (.var 1) duplicate13) Term.kestrel) duplicateBody :=
    .app zf k
  have body : HasType [] ctx
      (.app (.app (.app (.var 1) duplicate13) Term.kestrel) Term.identity)
      (.arr base base) :=
    .app zfk i
  have v : HasType [] [] residual13 shortResidualType :=
    .lam kz (.lam kb body)
  exact ⟨[], [], shortResultType, by simp,
    observerApply shortResultType (kb.arr (kb.arr kb)) residual13 v⟩

def duplicate17 : Term :=
  .lam (.lam
    (.app
      (.app (.var 1) (.app (.var 1) (.var 0)))
      (.var 2)))

private theorem duplicate17Typing :
    HasType d [base, polyId] duplicate17 duplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have b : HasType d [base, polyK, base, polyId] (.var 1) polyK :=
    .var rfl kc
  have c : HasType d [base, polyK, base, polyId] (.var 0) base :=
    .var rfl kb
  have a : HasType d [base, polyK, base, polyId] (.var 2) base :=
    .var rfl kb
  have bAt : HasType d [base, polyK, base, polyId] (.var 1)
      (.arr base (.arr base base)) :=
    .inst (.inst b kb) kb
  have inner : HasType d [base, polyK, base, polyId]
      (.app (.var 1) (.var 0)) (.arr base base) :=
    .app bAt c
  have bAtOuter : HasType d [base, polyK, base, polyId] (.var 1)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst b (kb.arr kb)) kb
  have doubled : HasType d [base, polyK, base, polyId]
      (.app (.var 1) (.app (.var 1) (.var 0))) duplicateBody :=
    .app bAtOuter inner
  have applied : HasType d [base, polyK, base, polyId]
      (.app (.app (.var 1) (.app (.var 1) (.var 0))) (.var 2))
      (.arr base base) :=
    .app doubled a
  exact .lam kc (.lam kb applied)

def residual17 : Term :=
  .lam (.lam
    (.app
      (.app (.var 1) duplicate17)
      Term.kestrel))

theorem residual17Fomega : Omega.Typable (.app observer residual17) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] duplicateType .star :=
    polyKKind.arr (kb.arr (kb.arr kb))
  let ctx := [base, polyId]
  have f : HasType [] ctx duplicate17 duplicateType := duplicate17Typing
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 1) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 1)
      (.arr duplicateType duplicateType) := .inst z kf
  have zf : HasType [] ctx (.app (.var 1) duplicate17) duplicateType :=
    .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 1) duplicate17) Term.kestrel) duplicateBody :=
    .app zf k
  have v : HasType [] [] residual17 residualType :=
    .lam kz (.lam kb body)
  exact ⟨[], [], resultType, by simp,
    observerApply resultType (kb.arr (kb.arr (kb.arr kb))) residual17 v⟩

def duplicate18 : Term :=
  .lam (.lam
    (.app
      (.app (.var 1) (.app (.var 1) (.var 2)))
      (.var 0)))

private theorem duplicate18Typing :
    HasType d [base, polyId] duplicate18 duplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have b : HasType d [base, polyK, base, polyId] (.var 1) polyK :=
    .var rfl kc
  have c : HasType d [base, polyK, base, polyId] (.var 0) base :=
    .var rfl kb
  have a : HasType d [base, polyK, base, polyId] (.var 2) base :=
    .var rfl kb
  have bAt : HasType d [base, polyK, base, polyId] (.var 1)
      (.arr base (.arr base base)) :=
    .inst (.inst b kb) kb
  have inner : HasType d [base, polyK, base, polyId]
      (.app (.var 1) (.var 2)) (.arr base base) :=
    .app bAt a
  have bAtOuter : HasType d [base, polyK, base, polyId] (.var 1)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst b (kb.arr kb)) kb
  have doubled : HasType d [base, polyK, base, polyId]
      (.app (.var 1) (.app (.var 1) (.var 2))) duplicateBody :=
    .app bAtOuter inner
  have applied : HasType d [base, polyK, base, polyId]
      (.app (.app (.var 1) (.app (.var 1) (.var 2))) (.var 0))
      (.arr base base) :=
    .app doubled c
  exact .lam kc (.lam kb applied)

def residual18 : Term :=
  .lam (.lam
    (.app
      (.app (.var 1) duplicate18)
      Term.kestrel))

theorem residual18Fomega : Omega.Typable (.app observer residual18) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] duplicateType .star :=
    polyKKind.arr (kb.arr (kb.arr kb))
  let ctx := [base, polyId]
  have f : HasType [] ctx duplicate18 duplicateType := duplicate18Typing
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 1) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 1)
      (.arr duplicateType duplicateType) := .inst z kf
  have zf : HasType [] ctx (.app (.var 1) duplicate18) duplicateType :=
    .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 1) duplicate18) Term.kestrel) duplicateBody :=
    .app zf k
  have v : HasType [] [] residual18 residualType :=
    .lam kz (.lam kb body)
  exact ⟨[], [], resultType, by simp,
    observerApply resultType (kb.arr (kb.arr (kb.arr kb))) residual18 v⟩

def duplicate19 : Term :=
  .lam
    (.app
      (.app (.var 0) (.app (.var 0) (.var 1)))
      Term.identity)

private theorem duplicate19Typing :
    HasType d [base, polyId] duplicate19 applyDuplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have b : HasType d [polyK, base, polyId] (.var 0) polyK :=
    .var rfl kc
  have a : HasType d [polyK, base, polyId] (.var 1) base :=
    .var rfl kb
  have cAt : HasType d [polyK, base, polyId] (.var 0)
      (.arr base (.arr base base)) :=
    .inst (.inst b kb) kb
  have inner : HasType d [polyK, base, polyId]
      (.app (.var 0) (.var 1)) (.arr base base) :=
    .app cAt a
  have cAtOuter : HasType d [polyK, base, polyId] (.var 0)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst b (kb.arr kb)) kb
  have doubled : HasType d [polyK, base, polyId]
      (.app (.var 0) (.app (.var 0) (.var 1))) duplicateBody :=
    .app cAtOuter inner
  have i : HasType d [polyK, base, polyId] Term.identity polyId :=
    identityTyping
  have applied : HasType d [polyK, base, polyId]
      (.app (.app (.var 0) (.app (.var 0) (.var 1))) Term.identity)
      (.arr base base) :=
    .app doubled i
  exact .lam kc applied

def residual19 : Term :=
  .lam (.lam
    (.app
      (.app (.var 1) duplicate19)
      Term.kestrel))

theorem residual19Fomega : Omega.Typable (.app observer residual19) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] applyDuplicateType .star :=
    polyKKind.arr (kb.arr kb)
  let ctx := [base, polyId]
  have f : HasType [] ctx duplicate19 applyDuplicateType := duplicate19Typing
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 1) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 1)
      (.arr applyDuplicateType applyDuplicateType) := .inst z kf
  have zf : HasType [] ctx (.app (.var 1) duplicate19)
      applyDuplicateType := .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 1) duplicate19) Term.kestrel)
      (.arr base base) := .app zf k
  have v : HasType [] [] residual19 shortResidualType :=
    .lam kz (.lam kb body)
  exact ⟨[], [], shortResultType, by simp,
    observerApply shortResultType (kb.arr (kb.arr kb)) residual19 v⟩

/-! S17-27, S17-28, and S17-29 move the K client under the first supplied
    function. -/

private abbrev longResultType : Ty := resultType

def triple27 : Term :=
  .lam (.lam (.lam
    (.app
      (.app (.var 2) (.app (.var 2) (.var 0)))
      (.var 1))))

private theorem triple27Typing :
    HasType d [polyId] triple27 (.arr polyK longResultType) := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have a : HasType d [base, base, polyK, polyId] (.var 2) polyK :=
    .var rfl kc
  have b : HasType d [base, base, polyK, polyId] (.var 1) base :=
    .var rfl kb
  have c : HasType d [base, base, polyK, polyId] (.var 0) base :=
    .var rfl kb
  have aAt : HasType d [base, base, polyK, polyId] (.var 2)
      (.arr base (.arr base base)) :=
    .inst (.inst a kb) kb
  have inner : HasType d [base, base, polyK, polyId]
      (.app (.var 2) (.var 0)) (.arr base base) :=
    .app aAt c
  have aAtOuter : HasType d [base, base, polyK, polyId] (.var 2)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst a (kb.arr kb)) kb
  have doubled : HasType d [base, base, polyK, polyId]
      (.app (.var 2) (.app (.var 2) (.var 0))) duplicateBody :=
    .app aAtOuter inner
  have applied : HasType d [base, base, polyK, polyId]
      (.app (.app (.var 2) (.app (.var 2) (.var 0))) (.var 1))
      (.arr base base) :=
    .app doubled b
  exact .lam kc (.lam kb (.lam kb applied))

def residual27 : Term :=
  .lam
    (.app
      (.app (.var 0) triple27)
      Term.kestrel)

theorem residual27Fomega : Omega.Typable (.app observer residual27) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] (.arr polyK longResultType) .star :=
    polyKKind.arr (kb.arr (kb.arr (kb.arr kb)))
  let ctx := [polyId]
  have f : HasType [] ctx triple27 (.arr polyK longResultType) := triple27Typing
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 0) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 0)
      (.arr (.arr polyK longResultType) (.arr polyK longResultType)) :=
    .inst z kf
  have zf : HasType [] ctx (.app (.var 0) triple27)
      (.arr polyK longResultType) := .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 0) triple27) Term.kestrel) longResultType :=
    .app zf k
  have v : HasType [] [] residual27 residualType := .lam kz body
  exact ⟨[], [], resultType, by simp,
    observerApply resultType (kb.arr (kb.arr (kb.arr kb))) residual27 v⟩

def triple28 : Term :=
  .lam (.lam (.lam
    (.app
      (.app (.var 2) (.app (.var 2) (.var 1)))
      (.var 0))))

private theorem triple28Typing :
    HasType d [polyId] triple28 (.arr polyK longResultType) := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have a : HasType d [base, base, polyK, polyId] (.var 2) polyK :=
    .var rfl kc
  have b : HasType d [base, base, polyK, polyId] (.var 1) base :=
    .var rfl kb
  have c : HasType d [base, base, polyK, polyId] (.var 0) base :=
    .var rfl kb
  have aAt : HasType d [base, base, polyK, polyId] (.var 2)
      (.arr base (.arr base base)) :=
    .inst (.inst a kb) kb
  have inner : HasType d [base, base, polyK, polyId]
      (.app (.var 2) (.var 1)) (.arr base base) :=
    .app aAt b
  have aAtOuter : HasType d [base, base, polyK, polyId] (.var 2)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst a (kb.arr kb)) kb
  have doubled : HasType d [base, base, polyK, polyId]
      (.app (.var 2) (.app (.var 2) (.var 1))) duplicateBody :=
    .app aAtOuter inner
  have applied : HasType d [base, base, polyK, polyId]
      (.app (.app (.var 2) (.app (.var 2) (.var 1))) (.var 0))
      (.arr base base) :=
    .app doubled c
  exact .lam kc (.lam kb (.lam kb applied))

def residual28 : Term :=
  .lam
    (.app
      (.app (.var 0) triple28)
      Term.kestrel)

theorem residual28Fomega : Omega.Typable (.app observer residual28) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] (.arr polyK longResultType) .star :=
    polyKKind.arr (kb.arr (kb.arr (kb.arr kb)))
  let ctx := [polyId]
  have f : HasType [] ctx triple28 (.arr polyK longResultType) := triple28Typing
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 0) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 0)
      (.arr (.arr polyK longResultType) (.arr polyK longResultType)) :=
    .inst z kf
  have zf : HasType [] ctx (.app (.var 0) triple28)
      (.arr polyK longResultType) := .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 0) triple28) Term.kestrel) longResultType :=
    .app zf k
  have v : HasType [] [] residual28 residualType := .lam kz body
  exact ⟨[], [], resultType, by simp,
    observerApply resultType (kb.arr (kb.arr (kb.arr kb))) residual28 v⟩

def triple29 : Term :=
  .lam (.lam
    (.app
      (.app (.var 1) (.app (.var 1) (.var 0)))
      Term.identity))

private theorem triple29Typing :
    HasType d [polyId] triple29 duplicateType := by
  have kb : HasKind d base .star := polyIdKind
  have kc : HasKind d polyK .star := polyKKind
  have a : HasType d [base, polyK, polyId] (.var 1) polyK :=
    .var rfl kc
  have b : HasType d [base, polyK, polyId] (.var 0) base :=
    .var rfl kb
  have aAt : HasType d [base, polyK, polyId] (.var 1)
      (.arr base (.arr base base)) :=
    .inst (.inst a kb) kb
  have inner : HasType d [base, polyK, polyId]
      (.app (.var 1) (.var 0)) (.arr base base) :=
    .app aAt b
  have aAtOuter : HasType d [base, polyK, polyId] (.var 1)
      (.arr (.arr base base) (.arr base (.arr base base))) :=
    .inst (.inst a (kb.arr kb)) kb
  have doubled : HasType d [base, polyK, polyId]
      (.app (.var 1) (.app (.var 1) (.var 0))) duplicateBody :=
    .app aAtOuter inner
  have i : HasType d [base, polyK, polyId] Term.identity polyId :=
    identityTyping
  have applied : HasType d [base, polyK, polyId]
      (.app (.app (.var 1) (.app (.var 1) (.var 0))) Term.identity)
      (.arr base base) :=
    .app doubled i
  exact .lam kc (.lam kb applied)

def residual29 : Term :=
  .lam
    (.app
      (.app (.var 0) triple29)
      Term.kestrel)

theorem residual29Fomega : Omega.Typable (.app observer residual29) := by
  have kb : HasKind [] base .star := polyIdKind
  have kz : HasKind [] polyId .star := polyIdKind
  have kf : HasKind [] duplicateType .star :=
    polyKKind.arr (kb.arr (kb.arr kb))
  let ctx := [polyId]
  have f : HasType [] ctx triple29 duplicateType := triple29Typing
  have k : HasType [] ctx Term.kestrel polyK := kestrelScheme
  have z : HasType [] ctx (.var 0) polyId := .var rfl kz
  have zAt : HasType [] ctx (.var 0)
      (.arr duplicateType duplicateType) := .inst z kf
  have zf : HasType [] ctx (.app (.var 0) triple29) duplicateType :=
    .app zAt f
  have body : HasType [] ctx
      (.app (.app (.var 0) triple29) Term.kestrel) duplicateBody :=
    .app zf k
  have v : HasType [] [] residual29 shortResidualType := .lam kz body
  exact ⟨[], [], shortResultType, by simp,
    observerApply shortResultType (kb.arr (kb.arr kb)) residual29 v⟩

end Problem5.Work.Q035SchemeTyping
