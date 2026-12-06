import Problem5.Work.Q091CapturedHead
import Problem5.Work.Q076Contraction
import Problem5.Work.Q068OneWayGraph
import Problem5.Work.Q074Anchors

namespace Problem5.Work.Q091CapturedTwoHead

open Omega Q043ConsumerSets
open Q001Basis (InScope)
open Q038SourceSemantics (Site)
open Q039LinearExpansion (Context redex)
open Q043ConsumerSets (Proper SystemF)
open Q062PrincipalGraph (Occ embedSite RawScope)
open Q071Principal (Literal vertex Selected Linked LambdaSite)
open Q071ProducerEdges
open Q072CanonicalCut (Laws atLam atApp)
open Q075Origin (pending)
open Problem5.Work.Q076Contraction (operand lawsAt lawsInHole)

/-! The requested two-head captured-parameter control.

    W = λp.(λz.y) (p y)
    M = λy.λa.(λx.x a) W

    The occurrence of `y` in the body of `λz` is external to W and has zero
    pending arguments.  Unlike the earlier control, p is used as a function,
    so the supplier head itself participates in the selected conflict. -/

def supplier : Term :=
  .lam (.app (.lam (.var 3)) (.app (.var 0) (.var 2)))

def redexBody : Term := .app (.var 0) (.var 1)

abbrev context : Context := .lam (.lam .hole)

def subject : Term := context.fill (redex redexBody supplier)

def terminal : Occ supplier (.var 3) :=
  .body (.fn (.body (.here : Occ supplier supplier)))

private abbrev sourceA (y : Positive.Ty) : Positive.Ty := .arr y y

theorem supplierScope : InScope 2 supplier := by
  simp [supplier,InScope]

theorem supplierOpen : ¬ InScope 0 supplier := by
  simp [supplier,InScope]

theorem terminalExternal : pending terminal = 0 := by
  simp [terminal,pending]

theorem supplierNeedsCapture : ¬ ∃ t, SystemF [] [] supplier t := by
  rintro ⟨t,typed⟩
  exact supplierOpen (Problem5.Work.Q091CapturedHead.systemFScope typed)

theorem positive {y : Positive.Ty} (vy : Positive.valid y = true) :
    Positive.HasType [] subject (.arr y (.arr (sourceA y) y)) := by
  unfold subject context
  apply Positive.HasType.lam vy
  apply Positive.HasType.lam (by simp [Positive.valid,vy])
  apply Positive.HasType.app (a := .arr (sourceA y) y)
  · apply Positive.HasType.lam (by simp [Positive.valid,vy])
    apply Positive.HasType.app (a := sourceA y)
    · exact .var (by simp) (by simp [Positive.valid,vy])
    · exact .var (by simp) (by simp [Positive.valid,vy])
  · apply Positive.HasType.lam (by simp [Positive.valid,vy])
    apply Positive.HasType.app (a := y)
    · apply Positive.HasType.lam (by simp [vy])
      exact .var (by simp) vy
    · apply Positive.HasType.app (a := y)
      · exact .var (by simp) (by simp [Positive.valid,vy])
      · exact .var (by simp) (by simp [vy])

private abbrev redexOcc : Occ subject
    (.app (.lam redexBody) supplier) :=
  .body (.body (.here : Occ subject subject))

private abbrev operandOcc : Occ subject supplier := .arg redexOcc

private abbrev bindSite : Site subject := .body (.body (.fn .result))
private abbrev supplierSite : Site subject := .body (.body (.arg .result))

theorem operandSelected :
    Selected subject (Problem5.Work.Q076Contraction.operand context redexBody supplier) := by
  let l := Literal subject
  have allLaws := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive
    (positive (y := .var 0) rfl)) .here .root
  obtain ⟨g,atR⟩ := lawsInHole context allLaws
  have fn := atR.2.2.1
  have body := fn.2.2
  have yes := body.1
  have input := (Q071Principal.deterministic l fn.1 fn.2.1 atR.2.1).1
  rw [← Option.some.inj body.2.2.1,input] at yes
  exact .call yes

theorem operandSite :
    Problem5.Work.Q076Contraction.operand context redexBody supplier =
      vertex (Literal subject) (embedSite operandOcc .result) := by
  rfl

theorem link :
    Linked subject (vertex (Literal subject) bindSite)
      (vertex (Literal subject) supplierSite) := by
  let l := Literal subject
  have allLaws := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive
    (positive (y := .var 0) rfl)) .here .root
  obtain ⟨g,atR⟩ := lawsInHole context allLaws
  have fn := atR.2.2.1
  have supplied := atR.2.2.2
  have body := supplied.2.2
  have inner := body.2.2.2
  have use := inner.1
  rw [← Option.some.inj inner.2.2.1] at use
  exact ⟨_,_,_,_,
    ⟨fn.1,.call atR.1,atR.2.1,operandSelected⟩,
    ⟨supplied.1,operandSelected,supplied.2.1,.call use⟩,
    .refl⟩

/-! A finite annotation bounds every actual conflict head.  The extra `quiet`
    label is the binder of the inner `λz`; it cannot be selected because the
    only edge producing it has a non-producer function label `p`. -/

private inductive Label where
  | outer | inner | bind | sup | z | p | quiet | val
  deriving DecidableEq

private def prod : Label → Prop
  | .outer | .inner | .bind | .sup | .z => True
  | .p | .quiet | .val => False

private def called : Label → Prop
  | .bind | .sup | .z | .p => True
  | .outer | .inner | .quiet | .val => False

private def edge (v a b : Label) : Prop := match v with
  | .outer => a = .val ∧ b = .inner
  | .inner => a = .p ∧ b = .val
  | .bind => a = .sup ∧ b = .val
  | .sup => a = .p ∧ b = .val
  | .z => a = .quiet ∧ b = .val
  | .p => a = .val ∧ b = .quiet
  | .quiet | .val => False

private theorem det : FunctionalOn edge prod := by
  intro v a b x y made e f
  cases v <;> simp_all [prod,edge]

private def labels : Site subject → Label :=
  atLam .outer .val
    (atLam .inner .p
      (atApp .val
        (atLam .bind .sup
          (atApp .val (fun _ => .sup) (fun _ => .p)))
        (atLam .sup .p
          (atApp .val
            (atLam .z .quiet (fun _ => .val))
            (atApp .quiet (fun _ => .p) (fun _ => .val))))))

private theorem laws : Laws edge prod called [] subject labels := by
  simp [subject,redex,redexBody,supplier,
    Q039LinearExpansion.Context.fill,Laws,labels,atLam,atApp,edge,prod,called]

private theorem needLabels {v : Label} (h : Need edge prod called v) :
    v = .bind ∨ v = .sup ∨ v = .z ∨ v = .p ∨ v = .val := by
  induction h with
  | @call v h => cases v <;> simp_all [called]
  | @result v a b _ made hit ih =>
      cases v <;> cases b <;> simp_all [prod,edge]

private theorem locate (s : Site subject) (hs : LambdaSite s)
    {a b : Label}
    (bad : ConflictAt edge prod (Need edge prod called) (labels s) a b) :
    s = bindSite ∨ s = supplierSite := by
  have head := bad.2.1
  have input := bad.2.2.2
  have made := Q074Anchors.lamAtOfSite hs
  have producer := bad.1
  have headLabels : labels s = .bind ∨ labels s = .sup ∨ labels s = .z := by
    have h := needLabels head
    cases hlabel : labels s <;> simp_all [prod]
  have notZ : labels s ≠ .z := by
    intro eq
    have quiet : a = .quiet := by
      have edgeAt := bad.2.2.1
      rw [eq] at edgeAt
      have pair : a = .quiet ∧ b = .val := by simpa [edge] using edgeAt
      exact pair.1
    subst a
    rcases needLabels bad.2.2.2 with h | h | h | h | h <;> simp_all
  have headLabels' : labels s = .bind ∨ labels s = .sup := by
    rcases headLabels with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (notZ h)
  rcases headLabels' with hbind | hsup
  · repeat' first | cases ‹Site _›
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | simp_all [labels,subject,redex,redexBody,supplier,
          Q039LinearExpansion.Context.fill,Q074Anchors.IsLamAt,
          atLam,atApp,prod]
  · repeat' first | cases ‹Site _›
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | simp_all [labels,subject,redex,redexBody,supplier,
          Q039LinearExpansion.Context.fill,Q074Anchors.IsLamAt,
          atLam,atApp,prod]

private theorem cover (bad : ConflictAt (Q071Principal.Edge (Literal subject))
    (Q071Principal.Producer (Literal subject))
    (Q071Principal.Selected subject) i a b) :
    i = vertex (Literal subject) bindSite ∨
      i = vertex (Literal subject) supplierSite := by
  obtain ⟨s,h,atS⟩ := Q072CanonicalCut.conflictAtSites laws det
    (fun s => s = bindSite ∨ s = supplierSite) locate bad
  rcases h with rfl | rfl
  · exact Or.inl atS.symm
  · exact Or.inr atS.symm

theorem atMostTwo : Q073Reduction.AtMostTwo subject :=
  ⟨vertex (Literal subject) bindSite,
    vertex (Literal subject) supplierSite,
    fun h => cover h⟩

/-! A closed strict target, for the whole unchanged subject. -/

private abbrev P : Ty := Q017IdentityTypes.P
private abbrev A : Ty := .arr P P
private theorem properP : Proper [] P := .all (.arr (.var rfl) (.var rfl))
private theorem properA : Proper [] A := .arr properP properP

theorem strictTarget :
    Proper [] (.arr P (.arr A P)) ∧
      SystemF [] [] subject (.arr P (.arr A P)) := by
  constructor
  · exact .arr properP (.arr properA properP)
  · unfold subject context
    apply SystemF.lam properP
    apply SystemF.lam properA
    apply SystemF.app (a := .arr A P)
    · apply SystemF.lam (Proper.arr properA properP)
      apply SystemF.app (a := A)
      · exact SystemF.var (by simp) (Proper.arr properA properP)
      · exact SystemF.var (by simp) properA
    · apply SystemF.lam (Proper.arr properP properP)
      apply SystemF.app (a := P)
      · apply SystemF.lam properP
        exact SystemF.var (by simp) properP
      · apply SystemF.app (a := P)
        · exact SystemF.var (by simp) (Proper.arr properP properP)
        · exact SystemF.var (by simp) properP

theorem strict :
    ∃ t, Proper [] t ∧ SystemF [] [] subject t :=
  ⟨_, strictTarget.1, strictTarget.2⟩

end Problem5.Work.Q091CapturedTwoHead
