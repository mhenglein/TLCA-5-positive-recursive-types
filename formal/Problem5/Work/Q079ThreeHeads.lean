import Problem5.Work.Q075OriginTrees
import Problem5.Work.Q074Anchors
import Problem5.Work.Q075Reciprocal

namespace Problem5.Work.Q079ThreeHeads

open Q038SourceSemantics (Site)
open Q043ConsumerSets (SystemF Proper)
open Q071ProducerEdges Q072CanonicalCut
open Q071Principal (Literal vertex Linked LambdaSite)

private abbrev first : Term := .app (.var 0) (.lam (.var 3))
private abbrev second : Term := .app (.var 0) (.var 3)
private abbrev third : Term := .app (.var 3) (.var 0)
private abbrev calls : Term := .app (.app (.app (.var 1) first) second) third
/-- λp t k. (λf. k (f (λx.t)) (f p) (p f)) (λg.t). -/
def subject : Term := .lam (.lam (.lam (.app (.lam calls) (.lam (.var 2)))))

private abbrev atom := Positive.Ty.var 0
private abbrev body := Positive.Ty.arr (.arr (.var 0) (.var 1)) (.var 1)
private abbrev fType := Positive.Ty.mu body
private abbrev pType := Positive.Ty.arr fType atom
private abbrev collector := Positive.Ty.arr atom (.arr atom (.arr atom atom))

/-- The two input edges in the recursive cycle put its bound variable in positive position. -/
theorem positive : Positive.HasType [] subject (.arr pType (.arr atom (.arr collector atom))) := by
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.lam rfl
  apply Positive.HasType.app (a := fType)
  · apply Positive.HasType.lam rfl
    have f : Positive.HasType [fType,collector,atom,pType] (.var 0) fType := .var rfl rfl
    have p : Positive.HasType [fType,collector,atom,pType] (.var 3) pType := .var rfl rfl
    have call := Positive.HasType.unfold (b := body) f
    exact .app (.app (.app (.var rfl rfl) (.app call (.lam rfl (.var rfl rfl)))) (.app call p)) (.app p f)
  · exact .fold (b := body) rfl (.lam rfl (.var rfl rfl))

private abbrev atomF := Omega.Ty.all .star (.arr (.var 0) (.var 0))
private abbrev constF := Omega.Ty.all .star (.arr (.var 0) atomF)
private abbrev joinF := Omega.Ty.arr atomF (.arr atomF (.arr atomF atomF))
private theorem atomProper : Proper d atomF := .all (.arr (.var rfl) (.var rfl))
private theorem constProper : Proper d constF := .all (.arr (.var rfl) atomProper)

/-- At the target, each use of a constant function instantiates its argument independently. -/
theorem strict : SystemF [] [] subject (.arr constF (.arr atomF (.arr joinF atomF))) := by
  have join : Proper [] joinF := .arr atomProper (.arr atomProper (.arr atomProper atomProper))
  apply SystemF.lam constProper
  apply SystemF.lam atomProper
  apply SystemF.lam join
  apply SystemF.app (a := constF)
  · apply SystemF.lam constProper
    have f : SystemF [] [constF,joinF,atomF,constF] (.var 0) constF := .var rfl constProper
    have p : SystemF [] [constF,joinF,atomF,constF] (.var 3) constF := .var rfl constProper
    have inner : SystemF [] [constF,joinF,atomF,constF] (.lam (.var 3)) constF :=
      .gen (.lam (.var rfl) (.var rfl atomProper))
    exact .app (.app (.app (.var rfl join) (.app (.inst f constProper) inner))
      (.app (.inst f constProper) p)) (.app (.inst p constProper) f)
  · exact .gen (.lam (.var rfl) (.var rfl atomProper))

private theorem applied (ann : Annotations e p u g (.app f a) v) :
    ∃ h x, u h ∧ e h x v ∧ Annotations e p u g f h ∧ Annotations e p u g a x := by
  cases ann with
  | app called edge fn arg => exact ⟨_,_,called,edge,fn,arg⟩

private theorem reads (typed : Annotations e p u g (.var i) v) : g[i]? = some v := by
  cases typed with
  | var h => exact h

/-- Each assignment of functional arrows to produced heads forces both length-zero links. -/
theorem reciprocal (ann : Annotations e p u g subject v) (det : FunctionalOn e p) :
    ∃ i j, Link e p (Need e p u) i j ∧ Link e p (Need e p u) j i := by
  cases ann with
  | lam _ _ atT =>
    cases atT with
    | lam _ _ atK =>
      cases atK with
      | lam _ _ atCall =>
        obtain ⟨_,_,_,callEdge,atF,actual⟩ := applied atCall
        cases atF with
        | lam callerMade callerEdge bodyF =>
          obtain ⟨rfl,rfl⟩ := det callerMade callerEdge callEdge
          cases actual with
          | lam fMade _ _ =>
            obtain ⟨_,_,_,_,pref3,callP⟩ := applied bodyF
            obtain ⟨_,_,_,_,pref2,callFP⟩ := applied pref3
            obtain ⟨_,_,_,_,_,callFA⟩ := applied pref2
            obtain ⟨_,_,u₁,e₁,h₁,a₁⟩ := applied callFA
            obtain ⟨_,_,u₂,e₂,h₂,a₂⟩ := applied callFP
            obtain ⟨_,_,u₃,e₃,h₃,a₃⟩ := applied callP
            cases Option.some.inj (reads h₁)
            cases Option.some.inj (reads h₂)
            cases Option.some.inj (reads a₂)
            cases Option.some.inj (reads h₃)
            cases Option.some.inj (reads a₃)
            obtain ⟨rfl,_⟩ := det fMade e₁ e₂
            cases a₁ with
            | lam pMade _ _ =>
              have forward : ConflictAt e p (Need e p u) _ _ _ := ⟨fMade,.call u₁,e₁,.call u₃⟩
              have reverse : ConflictAt e p (Need e p u) _ _ _ := ⟨pMade,.call u₃,e₃,.call u₁⟩
              exact ⟨_,_,⟨_,_,_,_,forward,reverse,.refl⟩,⟨_,_,_,_,reverse,forward,.refl⟩⟩

/-- The two conflicting heads are distinct in the least producer-only quotient of the raw syntax. -/
theorem principalCycle : ∃ i j, i ≠ j ∧ Linked subject i j ∧ Linked subject j i := by
  have ann := Q071Principal.annotated (Literal subject)
    (Q062PrincipalGraph.literalWellScoped (Q062PrincipalGraph.rawBoundedOfPositive positive))
    Q062PrincipalGraph.literalBinderLinks
  obtain ⟨i,j,ij,ji⟩ := reciprocal ann (Q071Principal.deterministic _)
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment
    (Q038SourceSemantics.sourceEquations positive (fun _ _ => False))
  obtain ⟨vals,real⟩ := Q071Principal.realized (Literal subject) (v := v) laws
  exact ⟨i,j,fun eq => Q071ProducerEdges.noSelfLink (vals := vals) real (eq ▸ ij),ij,ji⟩

private inductive Tag where | outerP | outerT | outerK | inner deriving DecidableEq
private def marked : Tag → Prop := (· = .inner)
private def edge (v a b : Tag) : Prop :=
  a = .inner ∧ b = match v with
    | .outerP => .outerT
    | .outerT => .outerK
    | _ => .inner

private def colors : Site subject → Tag :=
  atLam .outerP .inner (atLam .outerT .inner (atLam .outerK .inner (fun _ => .inner)))

private theorem laws : Laws edge (fun _ => True) marked [] subject colors := by
  simp [subject,Laws,colors,atLam,edge,marked]

private theorem functional : FunctionalOn edge (fun _ => True) :=
  fun _ l r => ⟨l.1.trans r.1.symm,l.2.trans r.2.symm⟩

private theorem innerOfSelected (s : Need edge (fun _ => True) marked t) : t = .inner := by
  induction s with
  | call h => exact h
  | result _ _ e ih => subst ih; exact e.2

private abbrev client : Site subject := .body (.body (.body (.fn .result)))
private abbrev actual : Site subject := .body (.body (.body (.arg .result)))
private abbrev argument : Site subject :=
  .body (.body (.body (.fn (.body (.fn (.fn (.arg (.arg .result))))))))

private theorem locate (s : Site subject) (lam : LambdaSite s) {a b : Tag}
    (bad : ConflictAt edge (fun _ => True) (Need edge (fun _ => True) marked) (colors s) a b) :
    s = client ∨ s = actual ∨ s = argument := by
  have yes := innerOfSelected bad.2.1
  have made := Q074Anchors.lamAtOfSite lam
  repeat' first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
                | exact False.elim (by contradiction : False)
                | exact False.elim (show False from made) | cases ‹Site _›

/-- Every genuine conflict is represented by one of the three inner lambda sites. -/
theorem atMostThree :
    ∃ x y z, ∀ {i a b}, ConflictAt (Q071Principal.Edge (Literal subject))
      (Q071Principal.Producer (Literal subject)) (Q071Principal.Selected subject) i a b →
      i = x ∨ i = y ∨ i = z := by
  refine ⟨vertex _ client,vertex _ actual,vertex _ argument,?_⟩
  intro i a b bad
  obtain ⟨s,one,eq⟩ := conflictAtSites laws functional
    (fun s => s = client ∨ s = actual ∨ s = argument) locate bad
  rcases one with rfl | rfl | rfl
  · exact .inl eq.symm
  · exact .inr (.inl eq.symm)
  · exact .inr (.inr eq.symm)

/-- Combining the witness with the global lower bound makes the minimum exact. -/
theorem notAtMostTwo : ¬ Q073Reduction.AtMostTwo subject := by
  obtain ⟨_,_,_,fwd,rev⟩ := principalCycle
  exact fun two => Q075OriginTrees.noReciprocal positive two fwd rev

end Problem5.Work.Q079ThreeHeads
