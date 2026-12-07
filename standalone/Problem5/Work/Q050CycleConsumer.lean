import Problem5.Work.Q049KCycle
import Problem5.Work.Q050SharedObserver

namespace Problem5.Work.Q050CycleConsumer

open Omega Q049KCycle

/-- One variable declaration y supplies all edges, each with its own derivation. -/
inductive Instances (d : List Kind) (y : Ty) : Ty → Nat → Ty → Prop where
  | empty (a : Ty) : Instances d y a 0 a
  | step : Instances d y a n b → HasType d [y] (.var 0) (.arr b c) →
      Instances d y a (n+1) c

def CycleDomain (d : List Kind) (y : Ty) :=
  ∃ a n, 0 < n ∧ Instances d y a n a

/-- A generation obligation that only concerns the operator's own arrow typings. -/
def ForcesCycle (f : Term) :=
  ∀ y z, HasType [] [] f (.arr y z) → CycleDomain [] y

theorem transfer (h : Instances d y a n b) (k : HasType d [] Term.kestrel y) :
    Chain d a n b := by
  induction h with
  | empty => exact .empty _
  | step _ atArrow ih =>
    have valid : Q015Reduction.Good d [] := fun _ _ impossible => by simp at impossible
    exact .step ih (Q015Reduction.fullBetaRoot atArrow k valid)

theorem rejectsK (cycle : CycleDomain d y) : ¬HasType d [] Term.kestrel y := by
  rintro hk
  obtain ⟨_,_,positive,path⟩ := cycle
  exact noCycle (transfer path hk) positive

theorem noTarget (scope : Q001Basis.InScope 0 f) (forces : ForcesCycle f) :
    ¬Omega.Typable (.app f Term.kestrel) := by
  intro typed
  have ks : Q001Basis.InScope 0 Term.kestrel := by change 1 < 2; decide
  obtain ⟨y,z,op,arg⟩ := (Q001Basis.closedInterface scope ks).mp typed
  exact rejectsK (forces y z op) arg

theorem separatorOfConsumer (hp : Positive.HasType [] f (.arr (.arr stream stream) a))
    (forces : ForcesCycle f) : Target.Separation :=
  ⟨_,⟨[],a,by simp,.app hp positiveEndomorphism⟩,
    noTarget (Q001Basis.scopeOfPositive hp) forces⟩

/-- Every pair of Church numerals has an actual arrow typing with a cycle-free input domain. -/
theorem numeralDomainsEscape (m n : Nat) :
    ∃ y z, HasType [] [] (.app (Q010.numeral m) (Q010.numeral n)) (.arr y z) ∧
      HasType [] [] Term.kestrel y ∧ ¬CycleDomain [] y := by
  have sc := Q001Basis.scopeOfPositive (Q010.positivePairKTyping m n)
  obtain ⟨y,z,op,arg⟩ := (Q001Basis.closedInterface sc.1 sc.2).mp
    ⟨[],[],_,by simp,Q010.numeralPairKTyping m n⟩
  exact ⟨y,z,op,arg,fun cycle => rejectsK cycle arg⟩

theorem numeralConsumersExcluded (m n : Nat) :
    ¬ForcesCycle (.app (Q010.numeral m) (Q010.numeral n)) := by
  obtain ⟨y,z,op,_,no⟩ := numeralDomainsEscape m n
  exact fun all => no (all y z op)

/-- This input escapes even when every source assignment forces the actual K to be an endomorphism. -/
theorem sharedObserverEscape (n : Nat) :
    HasType [] [] (Q050SharedObserver.head n) (.arr Q050SharedObserver.supplier Q050SharedObserver.resultTy) ∧
      ¬CycleDomain [] Q050SharedObserver.supplier ∧ ¬ ForcesCycle (Q050SharedObserver.head n) := by
  have typed := Q043ConsumerSets.embed (Q050SharedObserver.headTarget n)
  have no := fun cyc => rejectsK cyc (Q043ConsumerSets.embed Q050SharedObserver.kestrelTarget)
  exact ⟨typed,no,fun all => no (all _ _ typed)⟩

end Problem5.Work.Q050CycleConsumer
