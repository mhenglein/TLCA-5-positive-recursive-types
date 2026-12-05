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

/-- For any positive iteration count even arbitrary admissible labels retain the direct link. -/
theorem forcedLink {e : V → V → V → Prop} {prod use : V → Prop}
    (ann : Annotations e prod use ctx (iterator (n+1)) v) (det : FunctionalOn e prod) :
    ∃ l k, Link e prod (Need e prod use) l k := by
  cases ann with
  | lam _ _ outer =>
    cases outer with
    | @app l k result _ _ _ called applied fn ka =>
      cases fn with
      | @lam _ x b _ _ made declared it =>
        obtain ⟨rfl,rfl⟩ := det made declared applied
        cases it with
        | app callX _ vx _ =>
          cases vx with
          | var locX =>
            have eqX := Option.some.inj locX
            subst_vars
            cases ka with
            | @lam kh a inner _ _ kMade kEdge rest =>
              cases rest with
              | @lam _ j z _ _ innerMade innerEdge retained =>
                cases retained with
                | var locA =>
                  have eqA := Option.some.inj locA
                  subst_vars
                  have sK := Need.call (edge := e) (prod := prod) callX
                  have sInner := Need.result sK kMade kEdge
                  have sInput := Need.result sInner innerMade innerEdge
                  exact ⟨_,_,_,_,_,_,⟨made,.call called,declared,sK⟩,
                    ⟨kMade,sK,kEdge,sInput⟩,.refl⟩


theorem linkedIterator (n : Nat) :
    ∃ i j, i ≠ j ∧ Linked (iterator (Nat.succ n)) i j := by
  let M := iterator (Nat.succ n)
  have pos := positiveIterator (Nat.succ n)
  have ann := annotated (Literal M) (literalWellScoped (rawBoundedOfPositive pos)) literalBinderLinks
  obtain ⟨i,j,link⟩ := forcedLink ann (deterministic _)
  obtain ⟨v,_,laws⟩ := Q038SourceSemantics.rawAssignment (Q038SourceSemantics.sourceEquations pos (fun _ _ => False))
  obtain ⟨values,real⟩ := realized (Literal M) (v := v) laws
  refine ⟨i,j,?_,link⟩
  rintro rfl
  exact noSelfLink (edge := Edge (Literal M)) (prod := Producer (Literal M))
    (sel := Selected M) (vals := values) (i := i) real link

end Problem5.Work.Q074Iterator
