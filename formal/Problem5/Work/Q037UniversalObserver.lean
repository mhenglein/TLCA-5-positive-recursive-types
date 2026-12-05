import Problem5.Work.Q036MarkerRemoval

namespace Problem5.Work.Q037UniversalObserver

open Omega Q001Basis Q016Identity Q031FixedObserver
open Q027NormalTest (P)

def codeHead (m : Term) := Term.lam (.lam (Q027NormalTest.encode 1 0 m))
def operand (m : Term) := client 2 (codeHead m)
def subject (m : Term) := Term.app observer (operand m)

private abbrev atom := Q014Translation.SimpleTy.atom 0
private abbrev endo := Q014Translation.SimpleTy.arr atom atom
private abbrev lambdaType := Q014Translation.SimpleTy.arr endo atom
private abbrev appType := Q014Translation.SimpleTy.arr atom endo
private abbrev codeType := Q014Translation.SimpleTy.arr lambdaType (.arr appType atom)

/-- This ordinary simple type is independent of the input syntax and its target type. -/
def operandType := Q014Translation.SimpleTy.arr (.arr codeType (.arr endo (.arr endo atom))) atom

private theorem ordinaryHead (scope : InScope 0 m) :
    Ordinary [] (codeHead m) Q027NormalTest.simpleType :=
  .lam rfl (.lam rfl (Q027NormalTest.codeOrdinary m scope))

private theorem scopedHead (scope : InScope 0 m) : InScope 0 (codeHead m) :=
  scopeOfPositive (Q002.toPositive (ordinaryUnfold (ordinaryHead scope)))

theorem conditions (scope : InScope 0 m) :
    InScope 0 (operand m) ∧ Q027NormalTest.Normal (operand m) ∧
    SimplyTyped [] (operand m) operandType ∧
    occurrences 0 (feed 2 (.app (.var 0) (codeHead m))) = 1 := by
  have ordinary := clientOrdinary (ordinaryHead scope) 2
  have normal := Q027NormalTest.normalLam (Q027NormalTest.normalLam
    (Q027NormalTest.encodeNormal m 1 0))
  exact ⟨scopeOfPositive (Q002.toPositive (ordinaryUnfold ordinary)),
    clientNormal normal, simplyTypedOfOrdinary ordinary, usedOnce (scopedHead scope)⟩

-- Both labels are erased. The distinction selects the two operator argument slots.
private def label (abstraction : Bool) : Slot := ⟨abstraction, .var 1, rfl⟩
private def slotIndex (o : Slot) : Nat := if o.fold then 1 else 0

private def decorated : Term → Client
  | .var i => .var i
  | .lam b => .call (label true) (.lam (decorated b))
  | .app f u => .app (.call (label false) (decorated f)) (decorated u)

private theorem erases (m : Term) : (decorated m).erase = m := by
  induction m <;> simp_all [decorated, Client.erase]

private theorem fills (m : Term) (n : Nat) :
    (decorated m).fill n 2 slotIndex = Q027NormalTest.encode (n+1) n m := by
  induction m generalizing n <;> simp_all [decorated, Client.fill, slotIndex, label,
    Q027NormalTest.encode]

/-- The first three outer steps expose the two supplied helpers. -/
theorem suppliesHelpers (scope : InScope 0 m) : Steps (subject m) (feed 2 (codeHead m)) := by
  obtain ⟨v,h⟩ := clientReductions (n := 2) (scopedHead scope)
  exact .next (observerStep _) (.next v (.next h .refl))

/-- There is a reduction to the original M, without evaluating any of M's own redexes. -/
theorem reduces (scope : InScope 0 m) : Steps (subject m) m := by
  apply appendSteps (suppliesHelpers scope)
  let lib := [label false, label true]
  have red := recoverScoped (c := decorated m) (by rwa [erases]) lib slotIndex
  simpa [lib, head, nest, fills, erases, codeHead] using red

/-- The original input keeps every positive typing of its encoded observer. -/
theorem reflectsPositive (scope : InScope 0 m) (yes : Positive.HasType g (subject m) a) :
    Positive.HasType g m a := by
  have keep {x y : Term} (red : Steps x y) (h : Positive.HasType g x a) :
      Positive.HasType g y a := by
    induction red with
    | refl => exact h
    | next s _ ih => exact ih (Q036MarkerRemoval.Source.betaPreserves h s)
  exact keep (reduces scope) yes

private theorem keep (r : Steps m n) (h : HasType d [] m t) : HasType d [] n t := by
  induction r with
  | refl => exact h
  | next s _ ih => exact ih (Q015Reduction.subjectReduction h (by simp [Q015Reduction.Good]) s)

private theorem pKind : HasKind d P .star := .all (.arr (.var rfl) (.var rfl))
private theorem idAtP : HasType d g Term.identity P := .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- Pointwise equality of the entire Fω result spectrum in every kind context. -/
theorem sameType (scope : InScope 0 m) : HasType d [] (subject m) t ↔ HasType d [] m t := by
  refine ⟨keep (reduces scope), ?_⟩
  intro hm
  have kt := Q012.resultKind hm
  let a := Ty.arr P (.arr P t)
  have ka : HasKind d a .star := .arr pKind (.arr pKind kt)
  have typed : HasType d [P,P] m t := restrictTerm hm scope (by omega)
  have headProof : HasType d [] (codeHead m) a :=
    .lam pKind (.lam pKind (Q027NormalTest.encodeTyped typed rfl rfl))
  have headHere : HasType d [P] (codeHead m) a := restrictTerm headProof (scopedHead scope) (by omega)
  have z : HasType d [P] (.var 0) (.arr a a) := .inst (.var rfl pKind) ka
  have v : HasType d [] (operand m) (.arr P t) :=
    .lam pKind (.app (.app (.app z headHere) idAtP) idAtP)
  exact .app (.lam (.arr pKind kt) (.app (.var rfl (.arr pKind kt)) idAtP)) v

theorem typableIff (scope : InScope 0 m) : Omega.Typable (subject m) ↔ Omega.Typable m := by
  refine ⟨stepsKeep Q015Reduction.typableSubjectReduction (reduces scope), ?_⟩
  intro yes
  obtain ⟨a, h⟩ := Q019FixedType.closedTarget scope yes
  exact ⟨[], [], a, by simp, (sameType scope).mpr h⟩

/-- A Boolean decision procedure on just these observer inputs decides every closed M. -/
theorem decisionTransfer (test : Term → Bool)
    (correct : ∀ m, InScope 0 m → (test (operand m) = true ↔ Omega.Typable (subject m)))
    (scope : InScope 0 m) : test (operand m) = true ↔ Omega.Typable m :=
  (correct m scope).trans (typableIff scope)

theorem controls : HasType [] [] (subject Term.identity) P ∧
    ¬Omega.Typable (subject Q028PrefixObstruction.pair) :=
  ⟨(sameType (by change 0 < 1; decide)).mpr idAtP,
   fun h => Q028PrefixObstruction.pairUntypable ((typableIff (by
     simp [Q028PrefixObstruction.pair, Q013.witness, InScope])).mp h)⟩

end Problem5.Work.Q037UniversalObserver
