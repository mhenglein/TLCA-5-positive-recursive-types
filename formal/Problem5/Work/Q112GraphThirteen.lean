import Problem5.Work.Q038SourceSemantics

namespace Problem5.Work.Q112GraphThirteen

open Problem5
open Positive
open Q038SourceSemantics

inductive SignedWalk {V : Type} (value : V → Value) : V → List Bool → V → Prop where
  | nil : SignedWalk value i [] i
  | input {i l r j} {w : List Bool} :
      value i = arrow (value l) (value r) →
      SignedWalk value l w j →
      SignedWalk value i (false :: w) j
  | output {i l r j} {w : List Bool} :
      value i = arrow (value l) (value r) →
      SignedWalk value r w j →
      SignedWalk value i (true :: w) j

private theorem prefixAt (w : List Bool) (p : Path) (n : Nat) :
    prependPath w p n =
      if n < w.length then w[n]?.getD false else p (n - w.length) := by
  induction w generalizing n with
  | nil => simp [prependPath]
  | cons b w ih =>
    cases n with
    | zero => simp [prependPath, push]
    | succ n => simpa [prependPath, push] using ih n

private def periodic (w : List Bool) : Path :=
  fun n => w[n % w.length]?.getD false

private theorem prefixPeriodic (w : List Bool) :
    prependPath w (periodic w) = periodic w := by
  funext n
  rw [prefixAt]
  by_cases lt : n < w.length
  · simp [lt, periodic, Nat.mod_eq_of_lt lt]
  · rw [if_neg lt]
    have eq : (n - w.length) % w.length = n % w.length := by
      calc
        _ = ((n - w.length) + w.length) % w.length :=
          (Nat.add_mod_right _ _).symm
        _ = _ := by rw [Nat.sub_add_cancel (Nat.le_of_not_lt lt)]
    simp [periodic, eq]

private theorem walkValueSigned
    (value : V → Value) (walk : SignedWalk value i w j) (p : Path) :
    value i (prependPath w p) ↔
      (if oddInputs w then ¬ value j p else value j p) := by
  classical
  induction walk with
  | nil => simp [oddInputs, prependPath]
  | input eq _ ih =>
    rw [eq]
    simpa [arrow, prependPath, push, oddInputs, Bool.not_eq_true',
      apply_ite (fun q : Prop => ¬q)] using not_congr ih
  | output eq _ ih =>
    rw [eq]
    exact ih

theorem noOddSignedCycle
    (walk : SignedWalk (fun x : Value => x) i w i)
    (odd : oddInputs w = true) : False := by
  have loop := walkValueSigned (value := fun x : Value => x) walk (periodic w)
  rw [prefixPeriodic, odd, if_pos rfl] at loop
  exact (fun hn => hn (loop.mpr hn)) (fun ha => loop.mp ha ha)

theorem noOddSignedPath
    (walk : SignedWalk (fun x : Value => x) i w j) (close : j = i)
    (odd : oddInputs w = true) : False := by
  apply noOddSignedCycle (i := i) (w := w)
  · simpa [close] using walk
  · exact odd

theorem noOddIO {a b c d : Value}
    (ha : a = arrow b d) (hb : b = arrow c a) : False := by
  exact noOddSignedCycle (.input ha (.output hb .nil)) (by rfl)

theorem noOddEqI {a b c : Value}
    (ha : a = arrow b c) (close : b = a) : False := by
  exact noOddSignedPath (.input ha .nil) close (by rfl)

theorem noOddEqIO {a b c d e : Value}
    (ha : a = arrow b d) (hb : b = arrow e c)
    (close : c = a) : False := by
  exact noOddSignedPath (.input ha (.output hb .nil)) close (by rfl)

theorem noOddEqOI {a b c d e : Value}
    (ha : a = arrow d b) (hb : b = arrow c e)
    (close : c = a) : False := by
  exact noOddSignedPath (.output ha (.input hb .nil)) close (by rfl)

theorem noOddEqIOO {a b c d e f g : Value}
    (ha : a = arrow b d) (hb : b = arrow e c)
    (hc : c = arrow f g) (close : g = a) : False := by
  exact noOddSignedPath (.input ha (.output hb (.output hc .nil))) close (by rfl)

theorem noOddEqIII {a b c d e f g : Value}
    (ha : a = arrow b d) (hb : b = arrow c e)
    (hc : c = arrow f g) (close : f = a) : False := by
  exact noOddSignedPath (.input ha (.input hb (.input hc .nil))) close (by rfl)

theorem noOddEqIOOO {a b c d e f g h i : Value}
    (ha : a = arrow b d) (hb : b = arrow e c)
    (hc : c = arrow f g) (hd : g = arrow h i)
    (close : i = a) : False := by
  exact noOddSignedPath
    (.input ha (.output hb (.output hc (.output hd .nil)))) close (by rfl)

theorem noOddEqIOII {a b c d e f h i : Value}
    (ha : a = arrow b d) (hb : b = arrow e c)
    (hc : c = arrow d f) (hd : d = arrow h i)
    (close : h = a) : False := by
  exact noOddSignedPath
    (.input ha (.output hb (.input hc (.input hd .nil)))) close (by rfl)

theorem noOddEqOIO {a b c d e f g : Value}
    (ha : a = arrow d b) (hb : b = arrow c e)
    (hc : c = arrow f g) (close : g = a) : False := by
  exact noOddSignedPath (.output ha (.input hb (.output hc .nil))) close (by rfl)

theorem noOddEqOOIOOO {a b c d e f g h i j : Value}
    (ha : a = arrow d b) (hb : b = arrow e c)
    (hc : c = arrow b f) (hd : b = arrow g c)
    (he : c = arrow h d) (hf : d = arrow i j)
    (close : j = a) : False := by
  exact noOddSignedPath
    (.output ha (.output hb (.input hc
      (.output hd (.output he (.output hf .nil)))))) close (by rfl)

theorem noOddEqOOI {a b c d e f g : Value}
    (ha : a = arrow d b) (hb : b = arrow e c)
    (hc : c = arrow f g) (close : f = a) : False := by
  exact noOddSignedPath (.output ha (.output hb (.input hc .nil))) close (by rfl)

theorem noOddEqOIOO {a b c d e f g h : Value}
    (ha : a = arrow d b) (hb : b = arrow c e)
    (hc : c = arrow f d) (hd : d = arrow g h)
    (close : h = a) : False := by
  exact noOddSignedPath
    (.output ha (.input hb (.output hc (.output hd .nil)))) close (by rfl)

theorem noOddOI {a b c d : Value}
    (ha : a = arrow d b) (hb : b = arrow a c) : False := by
  exact noOddSignedCycle (.output ha (.input hb .nil)) (by rfl)

theorem noOddIOO {a b c d e f : Value}
    (ha : a = arrow b d) (hb : b = arrow e c)
    (hc : c = arrow f a) : False := by
  exact noOddSignedCycle (.input ha (.output hb (.output hc .nil))) (by rfl)

theorem noOddIII {a b c d e f : Value}
    (ha : a = arrow b d) (hb : b = arrow c e)
    (hc : c = arrow a f) : False := by
  exact noOddSignedCycle (.input ha (.input hb (.input hc .nil))) (by rfl)

theorem noOddIOOO {a b c d e f g h : Value}
    (ha : a = arrow b d) (hb : b = arrow e c)
    (hc : c = arrow f g) (hd : g = arrow h a) : False := by
  exact noOddSignedCycle
    (.input ha (.output hb (.output hc (.output hd .nil)))) (by rfl)

theorem noOddIOII {a b c d e f g : Value}
    (ha : a = arrow b d) (hb : b = arrow e c)
    (hc : c = arrow d f) (hd : d = arrow a g) : False := by
  exact noOddSignedCycle
    (.input ha (.output hb (.input hc (.input hd .nil)))) (by rfl)

theorem noOddOIO {a b c d e f : Value}
    (ha : a = arrow d b) (hb : b = arrow c e)
    (hc : c = arrow f a) : False := by
  exact noOddSignedCycle (.output ha (.input hb (.output hc .nil))) (by rfl)

theorem noOddOOIOOO {a b c d e f g h i : Value}
    (ha : a = arrow d b) (hb : b = arrow e c)
    (hc : c = arrow b f) (hd : b = arrow g c)
    (he : c = arrow h d) (hf : d = arrow i a) : False := by
  exact noOddSignedCycle
    (.output ha (.output hb (.input hc
      (.output hd (.output he (.output hf .nil)))))) (by rfl)

theorem noOddOOI {a b c d e f : Value}
    (ha : a = arrow d b) (hb : b = arrow e c)
    (hc : c = arrow a f) : False := by
  exact noOddSignedCycle (.output ha (.output hb (.input hc .nil))) (by rfl)

theorem noOddOIOO {a b c d e f g : Value}
    (ha : a = arrow d b) (hb : b = arrow c e)
    (hc : c = arrow f d) (hd : d = arrow g a) : False := by
  exact noOddSignedCycle
    (.output ha (.input hb (.output hc (.output hd .nil)))) (by rfl)

end Problem5.Work.Q112GraphThirteen
