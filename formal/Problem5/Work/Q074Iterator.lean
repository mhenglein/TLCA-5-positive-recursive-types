import Problem5.Work.Q010
import Problem5.Work.Q071Principal

namespace Problem5.Work.Q074Iterator

open Problem5
open Omega
open Q010
open Q043ConsumerSets
open Q062PrincipalGraph
open Q071Principal
open Q071ProducerEdges

/-! The family under study is

      M n = λa. (λx. x^n a) K,

    with the literal term left unreduced.  The recursive source type is
    R = μX.D → X, so K has the single source type R → R. -/

abbrev sourceD : Positive.Ty := .var 1
abbrev sourceR : Positive.Ty := .mu (.arr (.var 1) (.var 0))
abbrev sourceEndo : Positive.Ty := .arr sourceR sourceR

def iterator (n : Nat) : Term :=
  .lam (.app (.lam (Q010.iterTerm (.var 0) (.var 1) n)) Term.kestrel)

private theorem sourceK (g : List Positive.Ty) :
    Positive.HasType g Term.kestrel sourceEndo := by
  let body : Positive.Ty := .arr (.var 1) (.var 0)
  let r : Positive.Ty := .mu body
  change Positive.HasType g Term.kestrel (.arr r r)
  apply Positive.HasType.lam (a := r) rfl
  apply Positive.HasType.fold (b := body) (g := r :: g) rfl
  exact .lam rfl (.var rfl rfl)

private theorem sourceIter (n : Nat) :
    Positive.HasType [sourceEndo, sourceR]
      (Q010.iterTerm (.var 0) (.var 1) n) sourceR := by
  induction n with
  | zero => exact .var rfl rfl
  | succ n ih =>
      exact .app (.var rfl rfl) ih

/-- Every member of the family has the same positive recursive endomorphism
    type, including the zero-iteration member. -/
theorem positiveIterator (n : Nat) :
    Positive.HasType [] (iterator n) sourceEndo := by
  apply Positive.HasType.lam (a := sourceR) rfl
  apply Positive.HasType.app
  · apply Positive.HasType.lam (a := sourceEndo) rfl
    exact sourceIter n
  · exact sourceK [sourceR]

/-! Strict System F uses one polymorphic declaration for x.  At the jth use,
    instantiate x at T j and at the fixed proper type B, producing
    B → T j.  Thus T (j+1) = B → T j. -/

abbrev sfBase : Ty := .all .star (.arr (.var 0) (.var 0))
abbrev sfK : Ty := .all .star (.all .star
  (.arr (.var 1) (.arr (.var 0) (.var 1))))

def sfIter : Nat → Ty
  | 0 => sfBase
  | n+1 => .arr sfBase (sfIter n)

private theorem sfIterRename (n : Nat) :
    (sfIter n).rename Nat.succ = sfIter n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sfIter, Ty.rename, upRen, ih]

private theorem sfIterSubst (s : Nat → Ty) (n : Nat) :
    (sfIter n).subst s = sfIter n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sfIter, Ty.subst, liftSub, ih]

private theorem sfBaseProper : Proper d sfBase :=
  .all (.arr (.var rfl) (.var rfl))

private theorem sfKProper : Proper d sfK :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem sfIterProper (n : Nat) : Proper d (sfIter n) := by
  induction n with
  | zero => exact sfBaseProper
  | succ n ih => exact .arr sfBaseProper ih

private theorem sfKUse (n : Nat)
    (arg : SystemF [] [sfK, sfIter 0] u (sfIter n)) :
    SystemF [] [sfK, sfIter 0] (.app (.var 0) u) (sfIter (n+1)) := by
  have x : SystemF [] [sfK, sfIter 0] (.var 0) sfK :=
    .var rfl sfKProper
  have first := SystemF.inst x (sfIterProper (d := []) n)
  have second := SystemF.inst first (sfBaseProper (d := []))
  have second' : SystemF [] [sfK, sfIter 0] (.var 0)
      (.arr (sfIter n) (.arr sfBase (sfIter n))) := by
    simpa [sfK, sfIter, instantiate, Ty.subst, liftSub, sfIterRename,
      sfIterSubst] using second
  exact second'.app arg

private theorem sfIterBody (n : Nat) :
    SystemF [] [sfK, sfBase] (Q010.iterTerm (.var 0) (.var 1) n) (sfIter n) := by
  induction n with
  | zero => exact .var rfl sfBaseProper
  | succ n ih =>
      simpa [Q010.iterTerm, sfIter] using sfKUse (n := n) (arg := ih)

private theorem sfKTerm (d : List Kind) (e : List Ty) :
    SystemF d e Term.kestrel sfK := by
  exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))

/-- Every literal M n has a strict System F typing, before any beta reduction. -/
theorem systemFIterator (n : Nat) :
    ∃ t, Proper [] t ∧ SystemF [] [] (iterator n) t := by
  refine ⟨.arr sfBase (sfIter n), .arr sfBaseProper (sfIterProper n), ?_⟩
  apply SystemF.lam sfBaseProper
  apply SystemF.app
  · apply SystemF.lam sfKProper
    simpa using sfIterBody n
  · exact sfKTerm [] [sfBase]

/-! The unreduced family also contains the canonical producer link.  The
    proof below names only the first call of `x`; all later calls are
    irrelevant to the witness. -/

theorem linkedIterator (n : Nat) :
    ∃ i j, i ≠ j ∧ Linked (iterator (Nat.succ n)) i j := by
  let M : Term := iterator (Nat.succ n)
  let L : SiteLink M := literalSiteLink M
  let pOuter : Occ M M := .here
  let pApp : Occ M (.app (.lam (Q010.iterTerm (.var 0) (.var 1) (Nat.succ n)))
      Term.kestrel) := .body pOuter
  let pInner : Occ M (.lam (Q010.iterTerm (.var 0) (.var 1) (Nat.succ n))) :=
    .fn pApp
  let pFirstApp : Occ M (.app (.var 0)
      (Q010.iterTerm (.var 0) (.var 1) n)) := .body pInner
  let pXCall : Occ M (.var 0) := .fn pFirstApp
  let pK : Occ M Term.kestrel := .arg pApp
  let pKInner : Occ M (.lam (.var 1)) := .body pK
  let pKBodyVar : Occ M (.var 1) := .body pKInner
  have scopeX : Q062PrincipalGraph.SiteScope L pXCall
      [embedSite pInner .binder, embedSite pOuter .binder] := by
    exact Q062PrincipalGraph.SiteScope.fn
      (Q062PrincipalGraph.SiteScope.body
        (Q062PrincipalGraph.SiteScope.fn
          (Q062PrincipalGraph.SiteScope.body
            (Q062PrincipalGraph.SiteScope.root (M := M) (L := L)))))
  have scopeK : Q062PrincipalGraph.SiteScope L pKBodyVar
      [embedSite pKInner .binder, embedSite pK .binder,
        embedSite pOuter .binder] := by
    exact Q062PrincipalGraph.SiteScope.body
      (Q062PrincipalGraph.SiteScope.body
        (Q062PrincipalGraph.SiteScope.arg
          (Q062PrincipalGraph.SiteScope.body
            (Q062PrincipalGraph.SiteScope.root (M := M) (L := L)))))
  have xLink : LiteralLink M (embedSite pXCall .result)
      (embedSite pInner .binder) := by
    refine ⟨0, pXCall, [embedSite pInner .binder, embedSite pOuter .binder],
      Q062PrincipalGraph.rawScopeOfSiteScope (L := L) scopeX, ?_, rfl⟩
    rfl
  have kLink : LiteralLink M (embedSite pKBodyVar .result)
      (embedSite pK .binder) := by
    refine ⟨1, pKBodyVar,
      [embedSite pKInner .binder, embedSite pK .binder,
        embedSite pOuter .binder],
      Q062PrincipalGraph.rawScopeOfSiteScope (L := L) scopeK, ?_, rfl⟩
    rfl
  have sameXVar : Same L (embedSite pXCall .result)
      (embedSite pInner .binder) := Same.binder xLink
  have lamInner : ArrowAt (embedSite pInner .result)
      (embedSite pInner .binder) (embedSite (.body pInner) .result) := by
    exact liftArrowAt pInner ArrowAt.lam
  have appOuter : ArrowAt (embedSite (.fn pApp) .result)
      (embedSite (.arg pApp) .result) (embedSite pApp .result) := by
    exact liftArrowAt pApp ArrowAt.app
  have sameXK : Same L (embedSite pInner .binder)
      (embedSite pK .result) := by
    exact Same.input (L := L) (Same.refl (embedSite pInner .result))
      (Same.refl (embedSite pInner .result))
      (show LambdaSite (embedSite pInner .result) from ⟨_, pInner, rfl⟩)
      lamInner appOuter
  have sameCallK : Same L (embedSite pFirstApp .result)
      (embedSite pKInner .result) := by
    have sameHead : Same L (embedSite pXCall .result)
        (embedSite pK .result) := sameXVar.trans sameXK
    have appFirst : ArrowAt (embedSite pXCall .result)
        (embedSite (.arg pFirstApp) .result) (embedSite pFirstApp .result) := by
      exact liftArrowAt pFirstApp ArrowAt.app
    have lamK : ArrowAt (embedSite pK .result)
        (embedSite pK .binder) (embedSite pKInner .result) := by
      exact liftArrowAt pK ArrowAt.lam
    exact Same.output (L := L) sameHead sameHead
      (show LambdaSite (embedSite pK .result) from ⟨_, pK, rfl⟩)
      appFirst lamK
  have sameKVar : Same L (embedSite pKBodyVar .result)
      (embedSite pK .binder) := Same.binder kLink
  let qInner : Q071Principal.Vertex L :=
    Q071Principal.vertex L (embedSite pInner .result)
  let xInput : Q071Principal.Vertex L :=
    Q071Principal.vertex L (embedSite pInner .binder)
  let bodyOut : Q071Principal.Vertex L :=
    Q071Principal.vertex L (embedSite pFirstApp .result)
  have eqXVar : Q071Principal.vertex L (embedSite pXCall .result) = xInput := by
    exact Quotient.sound sameXVar
  have eqXK : xInput = Q071Principal.vertex L (embedSite pK .result) := by
    exact Quotient.sound sameXK
  have selectedInner : Need (Edge L) (Producer L) (Call L) qInner := by
    apply Need.call
    exact ⟨_, _, pApp, rfl⟩
  have prodInner : Producer L qInner := by
    exact ⟨_, ⟨_, pInner, rfl⟩, rfl⟩
  have edgeInner : Edge L qInner xInput bodyOut := by
    refine .site ?_
    exact lamInner
  have selectedX : Need (Edge L) (Producer L) (Call L) xInput := by
    exact eqXVar.symm ▸ Need.call ⟨_, _, pFirstApp, rfl⟩
  have selectedK : Need (Edge L) (Producer L) (Call L) xInput := selectedX
  have prodK : Producer L xInput := by
    refine ⟨_, ⟨_, pK, rfl⟩, ?_⟩
    exact eqXK.symm
  let qKInner : Q071Principal.Vertex L :=
    Q071Principal.vertex L (embedSite pKInner .result)
  have eqCallK : bodyOut = qKInner := by
    exact Quotient.sound sameCallK
  have selectedKInner : Need (Edge L) (Producer L) (Call L) qKInner := by
    exact eqCallK.symm ▸ Need.result selectedInner prodInner edgeInner
  have prodKInner : Producer L qKInner := by
    exact ⟨_, ⟨_, pKInner, rfl⟩, rfl⟩
  let qKBody : Q071Principal.Vertex L :=
    Q071Principal.vertex L (embedSite pKBodyVar .result)
  have edgeKInner : Edge L qKInner
      (Q071Principal.vertex L (embedSite pKInner .binder)) qKBody := by
    refine .site ?_
    exact liftArrowAt pKInner ArrowAt.lam
  have selectedKBody : Need (Edge L) (Producer L) (Call L) qKBody :=
    Need.result selectedKInner prodKInner edgeKInner
  have eqKVar : qKBody =
      Q071Principal.vertex L (embedSite pK .binder) := by
    exact Quotient.sound sameKVar
  have selectedKBinder : Need (Edge L) (Producer L) (Call L)
      (Q071Principal.vertex L (embedSite pK .binder)) :=
    eqKVar.symm ▸ selectedKBody
  have innerConflict : ConflictAt (Edge L) (Producer L) (Selected M)
      qInner xInput bodyOut :=
    ⟨prodInner, selectedInner, edgeInner, selectedX⟩
  have edgeK : Edge L xInput
      (Q071Principal.vertex L (embedSite pK .binder)) qKInner := by
    have edgeK0 : Edge L
        (Q071Principal.vertex L (embedSite pK .result))
        (Q071Principal.vertex L (embedSite pK .binder)) qKInner := by
      refine .site ?_
      exact liftArrowAt pK ArrowAt.lam
    exact eqXK.symm ▸ edgeK0
  have kConflict : ConflictAt (Edge L) (Producer L) (Selected M)
      xInput (Q071Principal.vertex L (embedSite pK .binder)) qKInner :=
    ⟨prodK, selectedK, edgeK, selectedKBinder⟩
  have link : Link (Edge L) (Producer L) (Selected M) qInner xInput :=
    ⟨xInput, bodyOut, (Q071Principal.vertex L (embedSite pK .binder)), qKInner,
      innerConflict, kConflict, .refl⟩
  have neq : qInner ≠ xInput := by
    intro eq
    obtain ⟨v, _, laws⟩ := Q038SourceSemantics.rawAssignment
      (Q038SourceSemantics.sourceEquations (positiveIterator (Nat.succ n))
        (fun _ _ => False))
    obtain ⟨values, real⟩ := realized L (v := v) laws
    exact Q071ProducerEdges.noSelfLink (edge := Edge L) (prod := Producer L)
      (sel := Selected M) (vals := values) (i := qInner) real (eq ▸ link)
  simpa [M, L, Literal] using ⟨qInner, xInput, neq, link⟩

end Problem5.Work.Q074Iterator
