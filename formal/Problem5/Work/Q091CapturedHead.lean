import Problem5.Work.Q075Origin
import Problem5.Work.Q043ConsumerSets
import Problem5.Work.Q001Basis
import Problem5.Work.Q076Contraction

namespace Problem5.Work.Q091CapturedHead

open Omega Q043ConsumerSets
open Q001Basis (InScope)
open Q038SourceSemantics (Site)
open Q062PrincipalGraph (Occ embedSite RawScope)
open Q071Principal (Literal vertex Selected Linked)
open Q071ProducerEdges (Need)
open Q072CanonicalCut (Laws)
open Q076Contraction (operand holeOcc atHole lawsAt lawsInHole)
open Q039LinearExpansion (Context redex)
open Q043ConsumerSets (Proper SystemF)
open Q075Origin (pending)

/-! A small open supplier whose head is captured from the enclosing context.
    The inner redex is intentional: it exercises the real context while the
    terminal occurrence of `y` still has zero pending arguments. -/

def capturedSupplier : Term :=
  .lam (.app (.lam (.var 2)) (.var 0))

def capturedClient : Term :=
  .lam (.app (.lam (.var 0)) capturedSupplier)

def capturedTerminal : Occ capturedSupplier (.var 2) :=
  .body (.fn (.body (.here : Occ capturedSupplier capturedSupplier)))

def capturedTerminalInClient : Occ capturedClient (.var 2) :=
  .body (.fn (.body (.arg (.body (.here : Occ capturedClient capturedClient)))))

theorem capturedSupplierScope : InScope 1 capturedSupplier := by
  simp [capturedSupplier,InScope]

theorem capturedSupplierOpen : ¬ InScope 0 capturedSupplier := by
  simp [capturedSupplier,InScope]

theorem capturedClientScope : InScope 0 capturedClient := by
  simp [capturedClient,capturedSupplier,InScope]

theorem systemFScope {d : List Kind} {e : List Ty} {m : Term} {t : Ty}
    (typed : SystemF d e m t) : InScope e.length m := by
  induction typed with
  | var loc _ => exact (List.getElem?_eq_some_iff.mp loc).choose
  | lam _ _ ih => exact ih
  | app _ _ hf hu => exact ⟨hf,hu⟩
  | gen _ ih => simpa using ih
  | inst _ _ ih => exact ih

theorem capturedSupplierNeedsCapture :
    ¬ ∃ t, SystemF [] [] capturedSupplier t := by
  rintro ⟨t, typed⟩
  exact capturedSupplierOpen (systemFScope typed)

theorem capturedTerminalIsExternal : pending capturedTerminal = 0 := by
  simp [capturedTerminal,pending]

theorem capturedTerminalInClientIsExternal : pending capturedTerminalInClient = 0 := by
  simp [capturedTerminalInClient,pending]

/-! The selected outer variable is typed from its actual declaration `y`.
    The declaration is not replaced by a package and is shifted under both
    lambdas crossed by the captured path. -/

theorem capturedSupplierType
    {d : List Kind} {a y : Ty}
    (pa : Proper d a) (py : Proper d y) :
    SystemF d [y] capturedSupplier (.arr a y) := by
  have head : SystemF d (a :: a :: [y]) (.var 2) y :=
    .var (by simp) py
  have called : SystemF d (a :: [y]) (.lam (.var 2)) (.arr a y) :=
    .lam pa head
  have argument : SystemF d (a :: [y]) (.var 0) a :=
    .var (by simp) pa
  have body : SystemF d (a :: [y])
      (.app (.lam (.var 2)) (.var 0)) y :=
    .app called argument
  exact .lam pa body

theorem capturedClientType
    {d : List Kind} {a y : Ty}
    (pa : Proper d a) (py : Proper d y) :
    SystemF d [] capturedClient (.arr y (.arr a y)) := by
  have supplier := capturedSupplierType pa py
  have identity : SystemF d [y] (.lam (.var 0))
      (.arr (.arr a y) (.arr a y)) := by
    exact .lam (.arr pa py) (.var (by simp) (.arr pa py))
  have body : SystemF d [y]
      (.app (.lam (.var 0)) capturedSupplier) (.arr a y) :=
    .app identity supplier
  exact .lam py body

/-! A second control keeps the captured parameter but also makes the operand
    genuinely selected.  The outer redex calls `x` on `a`; the supplier calls
    its own parameter `p`, so the literal graph has the outer conflict and the
    supplier-head conflict.  The external `y` has zero pending arguments inside
    a side subterm. The head path of the supplier itself ends at `p`. -/

def selectedSupplier : Term :=
  .lam (.app (.var 0) (.app (.lam (.var 3)) (.var 0)))

def selectedBody : Term := .app (.var 0) (.var 1)

abbrev selectedContext : Context := .lam (.lam .hole)

def selectedSubject : Term :=
  selectedContext.fill (redex selectedBody selectedSupplier)

def selectedTerminal : Occ selectedSupplier (.var 3) :=
  .body (.fn (.arg (.body (.here : Occ selectedSupplier selectedSupplier))))

private abbrev selectedA (y : Positive.Ty) : Positive.Ty :=
  .arr y y

theorem selectedSupplierScope : InScope 2 selectedSupplier := by
  simp [selectedSupplier,InScope]

theorem selectedSupplierOpen : ¬ InScope 0 selectedSupplier := by
  simp [selectedSupplier,InScope]

theorem selectedTerminalIsExternal : pending selectedTerminal = 0 := by
  simp [selectedTerminal,pending]

theorem selectedSupplierNeedsCapture :
    ¬ ∃ t, SystemF [] [] selectedSupplier t := by
  rintro ⟨t, typed⟩
  exact selectedSupplierOpen (systemFScope typed)

theorem selectedPositive {y : Positive.Ty} (vy : Positive.valid y = true) :
    Positive.HasType [] selectedSubject
      (.arr y (.arr (selectedA y) y)) := by
  unfold selectedSubject selectedContext
  apply Positive.HasType.lam vy
  apply Positive.HasType.lam (by simp [Positive.valid,vy])
  apply Positive.HasType.app (a := .arr (selectedA y) y)
  · apply Positive.HasType.lam (by simp [Positive.valid,vy])
    apply Positive.HasType.app (a := selectedA y)
    · have hx : Positive.HasType
          [(.arr (selectedA y) y), selectedA y, y]
          (.var 0) (.arr (selectedA y) y) :=
        .var (by simp) (by simp [Positive.valid,vy])
      exact hx
    · have ha : Positive.HasType
          [(.arr (selectedA y) y), selectedA y, y]
          (.var 1) (selectedA y) :=
        .var (by simp) (by simp [Positive.valid,vy])
      exact ha
  · apply Positive.HasType.lam (by simp [Positive.valid,vy])
    apply Positive.HasType.app (a := y)
    · exact .var (by simp) (by simp [Positive.valid,vy])
    · apply Positive.HasType.app (a := .arr y y)
      · apply Positive.HasType.lam (by simp [Positive.valid,vy])
        exact .var (by simp) vy
      · exact .var (by simp) (by simp [Positive.valid,vy])

private abbrev selectedRedex : Occ selectedSubject
    (.app (.lam selectedBody) selectedSupplier) :=
  .body (.body (.here : Occ selectedSubject selectedSubject))

private abbrev selectedOperandOcc : Occ selectedSubject selectedSupplier :=
  .arg selectedRedex

private abbrev selectedBindSite : Site selectedSubject :=
  .body (.body (.fn .result))

private abbrev selectedSupplierSite : Site selectedSubject :=
  .body (.body (.arg .result))

theorem selectedOperand :
    Selected selectedSubject
      (operand selectedContext selectedBody selectedSupplier) := by
  let l := Literal selectedSubject
  have allLaws := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive
    (selectedPositive (y := .var 0) rfl)) .here .root
  obtain ⟨g, atR⟩ := lawsInHole selectedContext allLaws
  have fn := atR.2.2.1
  have body := fn.2.2
  have yes := body.1
  have input := (Q071Principal.deterministic l fn.1 fn.2.1 atR.2.1).1
  rw [← Option.some.inj body.2.2.1,input] at yes
  exact .call yes

theorem selectedOperandSite :
    operand selectedContext selectedBody selectedSupplier =
      vertex (Literal selectedSubject) (embedSite selectedOperandOcc .result) := by
  rfl

theorem selectedLink :
    Linked selectedSubject (vertex (Literal selectedSubject) selectedBindSite)
      (vertex (Literal selectedSubject) selectedSupplierSite) := by
  let l := Literal selectedSubject
  have allLaws := lawsAt (Q062PrincipalGraph.rawBoundedOfPositive
    (selectedPositive (y := .var 0) rfl)) .here .root
  obtain ⟨g, atR⟩ := lawsInHole selectedContext allLaws
  have fn := atR.2.2.1
  have supplier := atR.2.2.2
  have body := supplier.2.2
  have use := body.1
  rw [← Option.some.inj body.2.2.1] at use
  exact ⟨_,_,_,_,
    ⟨fn.1,.call atR.1,atR.2.1,selectedOperand⟩,
    ⟨supplier.1,selectedOperand,supplier.2.1,.call use⟩,
    .refl⟩

end Problem5.Work.Q091CapturedHead
