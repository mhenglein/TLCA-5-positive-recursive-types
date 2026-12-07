import Problem5.Work.Q071ProducerEdges

namespace Problem5.Work.Q078PackageInterface

open Omega Q043ConsumerSets Q048OpenTails Q071ProducerEdges

/-- A closed scheme accepting every finite package at its first call. -/
structure PackageCaller (t : Ty) : Prop where
  stable : t.rename Nat.succ = t
  proper : ∀ {d}, Proper d t
  call : ∀ {d g f u n}, SystemF d g f t → SystemF d g u (packageTy n) →
    ∃ j, SystemF d g (.app f u) (packageTy j)

/-- A selected supplied head is high and its first operand is low and selected. -/
def FirstInput (edge : V → V → V → Prop) (prod use : V → Prop) (q : V) :=
  ∀ {S L}, Split edge prod use S L → S q → ¬ L q ∧ ∀ {a b}, edge q a b → S a ∧ L a

end Problem5.Work.Q078PackageInterface
