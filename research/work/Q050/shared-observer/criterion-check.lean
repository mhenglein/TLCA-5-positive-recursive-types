import Problem5.Work.Q050SharedObserver
import Problem5.Work.Q050CycleConsumer

namespace Problem5.Work.Q050SharedObserver.Replay
open Q043ConsumerSets Q050CycleConsumer

/-- The same explicit input declaration refutes the cohort-wide cycle demand, for every n. -/
theorem supplierHasNoCycle : ¬ CycleDomain [] supplier :=
  fun cycle => rejectsK cycle (embed kestrelTarget)

theorem doesNotForceCycle (n : Nat) : ¬ ForcesCycle (head n) :=
  fun forced => supplierHasNoCycle (forced supplier resultTy (embed (headTarget n)))

end Problem5.Work.Q050SharedObserver.Replay
