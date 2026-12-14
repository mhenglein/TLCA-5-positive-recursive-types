import Problem5.Work.Q120Hints

namespace Problem5.Work.Q120Stream
open Q115ShapeTyping (Shape)
open Q120Kernel (Done Resolved remaining)
open Q120Hints (Hint verified)

/-- Consume exactly one hint per generated term, including the empty case. -/
def check : List Term → List Hint → Bool
  | [], [] => true
  | m::ms, h::hs => verified m h && check ms hs
  | _, _ => false

theorem sound (ok : check ms hs = true) : Resolved ms := by
  induction ms generalizing hs with
  | nil => exact Q120Kernel.nil
  | cons t ts ih =>
    cases hs with
    | nil => contradiction
    | cons hint rest =>
      obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
      have first : Resolved [t] :=
        Q120Hints.solve (entries := [(t,hint)]) (by simpa using one)
      exact Q120Kernel.appendResolved first (ih tail)

theorem batch {k : Nat} {ss : List Shape} {hs : List Hint}
    (ok : check (ss.flatMap (remaining k)) hs = true) : Done k ss := sound ok

end Problem5.Work.Q120Stream
