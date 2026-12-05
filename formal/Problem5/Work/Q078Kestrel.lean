import Problem5.Work.Q080DelayedHeads

namespace Problem5.Work.Q078Kestrel

open Omega Q043ConsumerSets Q048OpenTails
open Q039LinearExpansion (Context redex)
open Q071Principal (Selected)
open Q071ProducerEdges (FunctionalOn)
open Q078IdentityTyping (PackageCaller FirstInput)

/-- K retains its first argument at a type chosen before the second argument. -/
abbrev kestrelScheme : Ty := Q078UnaryPackage.callerScheme 0 1

theorem kestrelAtScheme : SystemF d g Term.kestrel kestrelScheme :=
  .gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))

/-- One application of K adds one slot to the rank of its retained argument. -/
theorem kestrelCall (hf : SystemF d g f kestrelScheme) (hu : SystemF d g u (packageTy n)) :
    SystemF d g (.app f u) (packageTy (n+1)) := by
  simpa [Nat.add_comm] using Q078UnaryPackage.callerApply hf hu

theorem kestrelCaller : PackageCaller kestrelScheme := Q078UnaryPackage.generalCaller 0 1

/-- Selection propagates through the two arrows to the retained input. -/
theorem kestrelFirstInput
    (edge : V → V → V → Prop) (prod use : V → Prop) (q a b c : V)
    (madeQ : prod q) (madeB : prod b) (outer : edge q a b) (inner : edge b c a)
    (det : FunctionalOn edge prod) :
    FirstInput edge prod use q := by
  intro S L rules selected
  have highB := rules.body madeQ selected outer
  have highA := rules.body madeB highB inner
  have lowA : L a := rules.input madeQ selected outer highA |>.2
  have notLowQ : ¬ L q := rules.input madeQ selected outer highA |>.1
  refine ⟨notLowQ, ?_⟩
  intro x y qedge
  obtain ⟨rfl, rfl⟩ := det madeQ qedge outer
  exact ⟨highA, lowA⟩

/-- Any selected K supplier works in the unchanged positive two-head term. -/
theorem kestrelOriginal (c : Context)
    (pos : Positive.HasType [] (c.fill (redex b Term.kestrel)) ty)
    (two : Q073Reduction.AtMostTwo (c.fill (redex b Term.kestrel)))
    (needed : Selected (c.fill (redex b Term.kestrel)) (Q076Contraction.operand c b Term.kestrel)) :
    ∃ out, Proper [] out ∧ SystemF [] [] (c.fill (redex b Term.kestrel)) out :=
  Q080DelayedHeads.headOriginal (b := .var 1) c 0 1 .var pos two needed kestrelCaller kestrelAtScheme

end Problem5.Work.Q078Kestrel
