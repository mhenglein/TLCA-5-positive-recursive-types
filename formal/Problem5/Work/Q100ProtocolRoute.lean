import Problem5.Work.Q100SupplierProtocol
import Problem5.Work.Q100FrameRoute

namespace Problem5.Work.Q100ProtocolRoute

open Q071ProducerEdges (FunctionalOn)
open Q078PackageInterface (FirstInput)
open Q084SupplierSpine (Frame)
open Q099ClientProtocol (Protocol HasConstraint)
open Q100SupplierProtocol (plan hasConstraint)
open Q100FrameRoute (Trace)

/-- Read a protocol against the original edges. Ordinary slots have a later
    constrained input. At a constrained slot every admissible split must
    select the actual argument and mark it low. -/
theorem certify {V : Type} {edge : V → V → V → Prop} {prod use : V → Prop} {v : V} {fs : List (Frame V)}
    (D : Nat) (trace : Trace edge prod v fs) (det : FunctionalOn edge prod)
    (P : Protocol → V → Prop) (terminal : ∀ v n, P (.package n) v)
    (ordinary : ∀ {h a b p}, prod h → edge h a b → HasConstraint p → P p b → P (.skip p) h)
    (constrained : ∀ {h a b p}, prod h → edge h a b → FirstInput edge prod use h →
      P p b → P (.constrained D p) h) : P (plan D use fs) v := by
  classical
  induction trace with
  | nil => exact terminal _ _
  | @cons h a b ts made step _ ih =>
    by_cases selected : use a
    · rw [plan,if_pos selected]
      exact constrained made step
        (Q078IdentityTyping.firstInputOfSelected made step det (fun rules _ => rules.called selected)) ih
    · rw [plan,if_neg selected]
      by_cases marked : ∃ t ∈ ts, use t.input
      · rw [if_pos marked]
        exact ordinary made step (hasConstraint D marked) ih
      · rw [if_neg marked]
        exact terminal _ _

end Problem5.Work.Q100ProtocolRoute
