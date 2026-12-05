import Problem5.Work.Q068OneWayBoundary
import Problem5.Work.Q074Anchors

namespace Problem5.Work.Q068OneWayGraph

open Q068OneWayBoundary (before body beforePositive)
open Q038SourceSemantics (Site)
open Q071ProducerEdges Q072CanonicalCut
open Q071Principal (LambdaSite Literal vertex Linked)

private inductive Label where
  | outer | inner | bind | ident | val
  deriving DecidableEq

private def prod (v : Label) := v ≠ .val
private def called : Label → Prop
  | .outer | .inner => False
  | _ => True
private def edge (v a b : Label) : Prop := match v with
  | .outer => a = .val ∧ b = .inner
  | .inner | .ident => a = .val ∧ b = .val
  | .bind => a = .ident ∧ b = .val
  | .val => b = .val

private theorem det : FunctionalOn edge prod := by
  intro v a b x y made e f
  cases v <;> simp_all [prod,edge]

private def labels : Site before → Label :=
  atLam .outer .val (atLam .inner .val (atApp .val
    (atLam .bind .ident (atApp .val (atApp .val (atApp .val (fun _ => .val)
      (fun _ => .ident)) (fun _ => .ident)) (atApp .val (fun _ => .ident) (fun _ => .val))))
    (atLam .ident .val (fun _ => .val))))

private theorem laws : Laws edge prod called [] before labels := by
  simp [before,body,Term.identity,Laws,labels,atLam,atApp,edge,prod,called]

private theorem used (h : Need edge prod called v) : called v := by
  induction h with
  | call h => exact h
  | @result v a b _ made e ih => cases v <;> simp_all [edge,prod,called]

private abbrev leftSite : Site before := .body (.body (.fn .result))
private abbrev rightSite : Site before := .body (.body (.arg .result))
abbrev leftHead := vertex (Literal before) leftSite
abbrev rightHead := vertex (Literal before) rightSite

private theorem locate (s : Site before) (hs : LambdaSite s) {a b : Label}
    (bad : ConflictAt edge prod (Need edge prod called) (labels s) a b) :
    s = leftSite ∨ s = rightSite := by
  have yes := used bad.2.1
  have made := Q074Anchors.lamAtOfSite hs
  repeat' first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (show False from yes)
                | exact False.elim (show False from made) | cases ‹Site _›

private theorem cover (bad : ConflictAt (Q071Principal.Edge (Literal before))
    (Q071Principal.Producer (Literal before)) (Q071Principal.Selected before) i a b) :
    i = leftHead ∨ i = rightHead := by
  obtain ⟨s,h,atS⟩ := conflictAtSites laws det (fun s => s = leftSite ∨ s = rightSite) locate bad
  rcases h with rfl | rfl
  · exact Or.inl atS.symm
  · exact Or.inr atS.symm

theorem atMostTwo : Q073Reduction.AtMostTwo before := ⟨leftHead,rightHead,fun h => cover h⟩

private theorem direction (h : Link edge prod (Need edge prod called) i j) :
    i = .bind ∧ j = .ident := by
  obtain ⟨a,b,c,k,hi,hj,path⟩ := h
  have origin {x u v} (q : ConflictAt edge prod (Need edge prod called) x u v) :
      (x = .bind ∧ u = .ident) ∨ (x = .ident ∧ u = .val) := by
    obtain ⟨mx,sx,ex,_⟩ := q
    have y := used sx
    cases x <;> simp_all [edge,prod,called]
  have reach {x y} (p : Through edge prod (Need edge prod called) x y) : y = x ∨ y = .val := by
    induction p with
    | refl => exact Or.inl rfl
    | @next i a b j mi yi e _ ih =>
      have yes := used yi
      have out : b = .val := by cases i <;> simp_all [called,edge,prod]
      grind
  have l := origin hi
  have r := origin hj
  have ends := reach path
  grind

private theorem forced (h : Annotations e p u g before v) (fd : FunctionalOn e p) :
    ∃ i j, Link e p (Need e p u) i j := by
  cases h with
  | lam _ _ ha =>
    cases ha with
    | lam _ _ hc =>
      cases hc with
      | app usedL applied fn arg =>
        cases fn with
        | lam madeL declared client =>
          obtain ⟨rfl,rfl⟩ := fd madeL declared applied
          cases arg with
          | lam madeI identEdge var =>
            cases var with
            | var loc =>
              cases Option.some.inj loc
              cases client with
              | app _ _ _ last =>
                cases last with
                | app usedI _ vx _ =>
                  cases vx with
                  | var locX =>
                    cases Option.some.inj locX
                    have si := Need.call (edge := e) (prod := p) usedI
                    have ci : ConflictAt e p (Need e p u) _ _ _ :=
                      ⟨madeI,si,identEdge,.result si madeI identEdge⟩
                    have cl : ConflictAt e p (Need e p u) _ _ _ :=
                      ⟨madeL,.call usedL,declared,si⟩
                    exact ⟨_,_,_,_,_,_,cl,ci,.refl⟩

/-- Exactly one ordered pair links in the least quotient of the literal counterexample. -/
theorem uniqueLink : leftHead ≠ rightHead ∧ ∀ i j, Linked before i j ↔ i = leftHead ∧ j = rightHead := by
  obtain ⟨f,images⟩ := factorSites laws det
  have left : f.map leftHead = .bind := images leftSite
  have right : f.map rightHead = .ident := images rightSite
  have only {i j} (h : Linked before i j) : i = leftHead ∧ j = rightHead := by
    have ends := direction (mapLink f h)
    obtain ⟨_,_,_,_,c1,c2,_⟩ := h
    have e1 := cover c1
    have e2 := cover c2
    grind
  have ann := Q071Principal.annotated (Literal before)
    (Q062PrincipalGraph.literalWellScoped (Q062PrincipalGraph.rawBoundedOfPositive beforePositive))
    Q062PrincipalGraph.literalBinderLinks
  obtain ⟨_,_,link⟩ := forced ann (Q071Principal.deterministic _)
  obtain ⟨rfl,rfl⟩ := only link
  refine ⟨by grind,fun i j => ⟨only,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact link

/-- The argument I of the designated redex is selected in the original principal graph. -/
theorem operandSelected : Q071Principal.Selected before rightHead := by
  obtain ⟨_,_,_,_,_,bad,_⟩ := (uniqueLink.2 leftHead rightHead).2 ⟨rfl,rfl⟩
  exact bad.2.1

end Problem5.Work.Q068OneWayGraph
