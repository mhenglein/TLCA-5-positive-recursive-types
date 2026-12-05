import Problem5.Work.Q071Principal

namespace Problem5.Work.Q075Reciprocal

open Q071ProducerEdges Q043ConsumerSets

/-- λp k. (λf. (λg. k (f g) (g f)) (λx.p)) (λx.p) -/
def calls : Term := .app (.app (.var 2) (.app (.var 1) (.var 0))) (.app (.var 0) (.var 1))
def subject : Term := .lam (.lam (.app (.lam (.app (.lam calls) (.lam (.var 3)))) (.lam (.var 2))))

private abbrev atom := Positive.Ty.var 0
private abbrev body := Positive.Ty.arr (.arr (.var 0) (.var 1)) (.var 1)
private abbrev leftTy := Positive.Ty.mu body
private abbrev rightTy := Positive.Ty.arr leftTy atom
private abbrev joinTy := Positive.Ty.arr atom (.arr atom atom)

theorem positive : Positive.HasType [] subject (.arr atom (.arr joinTy atom)) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := leftTy)
  · apply Positive.HasType.lam rfl
    apply Positive.HasType.app (a := rightTy)
    · apply Positive.HasType.lam rfl
      have f : Positive.HasType [rightTy,leftTy,joinTy,atom] (.var 1) leftTy := .var rfl rfl
      have g : Positive.HasType [rightTy,leftTy,joinTy,atom] (.var 0) rightTy := .var rfl rfl
      have fg := Positive.HasType.app (Positive.HasType.unfold (b := body) f) g
      exact .app (.app (.var rfl rfl) fg) (.app g f)
    · exact .lam rfl (.var rfl rfl)
  · exact .fold (b := body) rfl (.lam rfl (.var rfl rfl))

private abbrev pTy := Omega.Ty.all .star (.arr (.var 0) (.var 0))
private abbrev constantTy := Omega.Ty.all .star (.arr (.var 0) pTy)
private abbrev collectorTy := Omega.Ty.arr pTy (.arr pTy pTy)
private theorem pProper : Proper d pTy := .all (.arr (.var rfl) (.var rfl))
private theorem constantProper : Proper d constantTy := .all (.arr (.var rfl) pProper)

theorem strict : SystemF [] [] subject (.arr pTy (.arr collectorTy pTy)) := by
  have join : Proper [] collectorTy := .arr pProper (.arr pProper pProper)
  apply SystemF.lam pProper
  apply SystemF.lam join
  apply SystemF.app (a := constantTy)
  · apply SystemF.lam constantProper
    apply SystemF.app (a := constantTy)
    · apply SystemF.lam constantProper
      have f : SystemF [] [constantTy,constantTy,collectorTy,pTy] (.var 1) constantTy := .var rfl constantProper
      have g : SystemF [] [constantTy,constantTy,collectorTy,pTy] (.var 0) constantTy := .var rfl constantProper
      exact .app (.app (.var rfl join) (.app (.inst f constantProper) g)) (.app (.inst g constantProper) f)
    · exact .gen (.lam (.var rfl) (.var rfl pProper))
  · exact .gen (.lam (.var rfl) (.var rfl pProper))

private theorem supply (ann : Annotations e prod use ctx (.app (.lam m) u) v)
    (det : FunctionalOn e prod) : ∃ a, Annotations e prod use (a :: ctx) m v ∧ Annotations e prod use ctx u a := by
  cases ann with
  | app _ applied fn arg =>
    cases fn with
    | lam made edge inner =>
      obtain ⟨rfl,rfl⟩ := det made edge applied
      exact ⟨_,inner,arg⟩

private theorem literalCall (ann : Annotations e prod use ctx (.app (.var i) (.var j)) v)
    (fn : ctx[i]? = some f) (arg : ctx[j]? = some a) : use f ∧ e f a v := by
  cases ann with
  | app called edge lf la =>
    cases lf with
    | var locF =>
      cases la with
      | var locA =>
        obtain rfl := Option.some.inj (locF.symm.trans fn)
        obtain rfl := Option.some.inj (locA.symm.trans arg)
        exact ⟨called,edge⟩

/-- Both directed links have length zero, in every admissible annotation. -/
theorem reciprocal (ann : Annotations e prod use ctx subject v) (det : FunctionalOn e prod) :
    ∃ f g, Link e prod (Need e prod use) f g ∧ Link e prod (Need e prod use) g f := by
  cases ann with
  | lam _ _ bodyP =>
    cases bodyP with
    | lam _ _ bodyK =>
      obtain ⟨f,bodyF,fArg⟩ := supply bodyK det
      obtain ⟨g,bodyG,gArg⟩ := supply bodyF det
      cases fArg with
      | lam madeF _ _ =>
        cases gArg with
        | lam madeG _ _ =>
          cases bodyG with
          | app _ _ prefixCall right =>
            cases prefixCall with
            | app _ _ _ left =>
              obtain ⟨uf,ef⟩ := literalCall left rfl rfl
              obtain ⟨ug,eg⟩ := literalCall right rfl rfl
              have cf : ConflictAt e prod (Need e prod use) f g _ := ⟨madeF,.call uf,ef,.call ug⟩
              have cg : ConflictAt e prod (Need e prod use) g f _ := ⟨madeG,.call ug,eg,.call uf⟩
              exact ⟨f,g,⟨_,_,_,_,cf,cg,.refl⟩,⟨_,_,_,_,cg,cf,.refl⟩⟩

theorem principalCycle : ∃ f g, f ≠ g ∧ Q071Principal.Linked subject f g ∧ Q071Principal.Linked subject g f := by
  have ann := Q071Principal.annotated (Q071Principal.Literal subject)
    (Q062PrincipalGraph.literalWellScoped (Q062PrincipalGraph.rawBoundedOfPositive positive))
    Q062PrincipalGraph.literalBinderLinks
  obtain ⟨f,g,fg,gf⟩ := reciprocal ann (Q071Principal.deterministic _)
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations positive (fun _ _ => False))
  obtain ⟨values,real⟩ := Q071Principal.realized (Q071Principal.Literal subject) (v := v) laws
  refine ⟨f,g,?_,fg,gf⟩
  rintro rfl
  exact noSelfLink (edge := Q071Principal.Edge (Q071Principal.Literal subject))
    (prod := Q071Principal.Producer (Q071Principal.Literal subject)) (sel := Q071Principal.Selected subject)
    (vals := values) (i := f) real fg

end Problem5.Work.Q075Reciprocal
