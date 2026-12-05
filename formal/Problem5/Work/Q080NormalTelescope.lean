import Problem5.Work.Q062LowLabels
import Problem5.Work.Q041SingleProducer

namespace Problem5.Work.Q080NormalTelescope

open Q038SourceSemantics (Value arrow)
open Q041SingleProducer (output)
open Q062LowLabels (Outputs)

/-- Follow n semantic arrow outputs. This is defined on every stream value. -/
def right : Nat → Value → Value
  | 0, v => v
  | n+1, v => output (right n v)

theorem outputOfArrow (a b : Value) : output (arrow a b) = b := rfl

theorem rightAdd (a b : Nat) (v : Value) : right b (right a v) = right (a+b) v := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg output ih

private theorem roundTrips (h : right p v = v) (n : Nat) : right (n*p) v = v := by
  induction n with
  | zero => simp [right]
  | succ n ih => rw [Nat.succ_mul,← rightAdd,ih,h]

/-- Every later output on a periodic orbit reaches its start by outputs.
    The given equality has strictly positive period. -/
theorem returnFromLater (same : right (p+1) v = v) (later : Nat) :
    ∃ back, right back (right later v) = v := by
  let length := later*(p+1)
  have enough : later ≤ length := by simp [length,Nat.mul_succ]
  exact ⟨length-later,by rw [rightAdd,Nat.add_sub_cancel' enough]; exact roundTrips same later⟩

private theorem outputPath (n : Nat) (v : Value) : Outputs Q041SingleProducer.edge v (right n v) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    obtain ⟨a,b,eq⟩ := Q042SingleConsumer.split (right n v)
    have out : output (right n v) = b := eq ▸ outputOfArrow a b
    change Outputs _ v (output (right n v))
    rw [out]
    exact ih.snoc (Q041SingleProducer.edgeSpec eq)

/-- An arrow input cannot reach a later output of its own head by outputs
    once that head has a nonempty output period. Both path lengths may be zero. -/
theorem excludesPeriodicInput (op : v = arrow a b) (period : right (p+1) v = v)
    (returns : right m a = right k v) : False := by
  obtain ⟨n,back⟩ := returnFromLater period k
  have closed : right (m+n) a = v := by rw [← rightAdd,returns,back]
  exact Q062LowLabels.noOutputReturn (vals := id) (fun _ _ _ h => Q041SingleProducer.edgeSound h)
    (Q041SingleProducer.edgeSpec op) (closed ▸ outputPath (m+n) a)

/-- In a finite lambda prefix, the head of the lambda binding the returned
    variable cannot equal the head of any other leading lambda. Indices count
    from the outside. The final body may make zero or more calls on that input. -/
theorem distinctAtHead (ja : j < k) (apart : i ≠ j)
    (binder : right j root = arrow a b) (calls : right m a = right k root) :
    right i root ≠ right j root := by
  intro equal
  have later : right m a = right (k-j) (right j root) := by
    rwa [rightAdd,Nat.add_sub_cancel' (Nat.le_of_lt ja)]
  by_cases order : j < i
  · have span : i = j+(i-j-1+1) := by omega
    have per : right (i-j-1+1) (right j root) = right j root := by rwa [rightAdd,← span]
    exact excludesPeriodicInput binder per later
  · have step : i+(j-i-1+1) = j := by omega
    have per : right (j-i-1+1) (right j root) = right j root := by
      calc
        _ = right (j-i-1+1) (right i root) := congrArg _ equal.symm
        _ = right j root := by rw [rightAdd,step]
    exact excludesPeriodicInput binder per later

end Problem5.Work.Q080NormalTelescope
