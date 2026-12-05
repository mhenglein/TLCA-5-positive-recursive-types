import Problem5.Work.Q038SourceSemantics
import Problem5.Work.Q014Translation

namespace Problem5.Work.Q058StreamOrigin

open Positive
open Q038SourceSemantics (push)

/-- In the two-element truth lattice a monotone F reaches its least fixed point at F(false). -/
def truth : Ty → (Nat → Bool) → Bool
  | .var i, e => e i
  | .arr a b, e => !(truth a e) || truth b e
  | .mu b, e => truth b (push e false)

private def direction (pos x y : Bool) : Prop :=
  if pos then (x = true → y = true) else (y = true → x = true)

private theorem arrowDirection {p x x' y y' : Bool} (hx : direction (!p) x x')
    (hy : direction p y y') : direction p (!x || y) (!x' || y') := by
  cases p <;> cases x <;> cases x' <;> cases y <;> cases y' <;> simp_all [direction]

private theorem variance (t : Ty) (sign : sameSign i p t = true)
    (atI : e i = true → e' i = true) (other : ∀ j, j ≠ i → e j = e' j) :
    direction p (truth t e) (truth t e') := by
  induction t generalizing e e' i p with
  | var j =>
    by_cases eq : j = i
    · subst j
      have yes : p = true := by simpa [sameSign] using sign
      subst p; exact atI
    · rw [truth,truth,other j eq]; cases p <;> exact id
  | arr a b ha hb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp sign
    exact arrowDirection (ha sa atI other) (hb sb atI other)
  | mu b ih =>
    apply ih (i := i+1) sign atI
    intro j ne
    cases j with
    | zero => rfl
    | succ k => exact other k (fun eq => ne (congrArg Nat.succ eq))

private theorem ren (t : Ty) (r : Nat → Nat) (e : Nat → Bool) :
    truth (t.rename r) e = truth t (fun i => e (r i)) := by
  induction t generalizing e r with
  | var => rfl
  | arr a b ha hb => simp only [Ty.rename,truth,ha,hb]
  | mu b ih =>
    rw [Ty.rename,truth,ih,truth]
    apply congrArg (truth b)
    funext i
    cases i <;> rfl

private theorem sub (t : Ty) (s : Nat → Ty) (e : Nat → Bool) :
    truth (t.subst s) e = truth t (fun i => truth (s i) e) := by
  induction t generalizing e s with
  | var => rfl
  | arr a b ha hb => simp only [Ty.subst,truth,ha,hb]
  | mu b ih =>
    rw [Ty.subst,truth,ih,truth]
    apply congrArg (truth b)
    funext i
    cases i with
    | zero => rfl
    | succ n => exact ren (s n) Nat.succ (push e false)

theorem unfoldTruth (validMu : valid (.mu b) = true) (e : Nat → Bool) :
    truth (.mu b) e = truth (unfoldBody b) e := by
  rw [unfoldBody,sub]
  refine Eq.trans (b := truth b (push e (truth b (push e false)))) ?_ (congrArg (truth b) ?_)
  · change truth b (push e false) = truth b (push e (truth b (push e false)))
    cases h : truth b (push e false) with
    | false => exact h.symm
    | true =>
      symm
      exact variance b (Bool.and_eq_true_iff.mp validMu).2
        (e := push e false) (e' := push e true) (by simp [push])
        (fun j ne => by cases j <;> simp_all [push]) h
  · funext i; cases i <;> rfl

/-- A false result under an environment making every declaration true rules out a source derivation. -/
theorem sound (ht : Positive.HasType g m a) (e : Nat → Bool)
    (env : ∀ (i : Nat) t, g[i]? = some t → truth t e = true) : truth a e = true := by
  induction ht with
  | var loc _ => exact env _ _ loc
  | @lam t g m a _ _ ih =>
    cases h : truth t e with
    | false => simp [truth,h]
    | true =>
      have body := ih (by
        intro i b loc
        cases i with
        | zero => simp at loc; subst b; exact h
        | succ i => exact env i b loc)
      simp [truth,h,body]
  | app _ _ hf hu =>
    have op := hf env
    simpa [truth,hu env] using op
  | fold ok _ ih => rw [unfoldTruth ok]; exact ih env
  | unfold src ih => rw [← unfoldTruth (Q001Basis.resultValid src)]; exact ih env

private def inhabitedData : Nat → Bool := fun _ => true

private theorem simpleTrue (a : Q014Translation.SimpleTy) (r : Nat → Nat) (e : Nat → Bool)
    (all : ∀ i, e (r i) = true) : truth (a.code r) e = true := by
  induction a with
  | atom i => exact all i
  | arr a b _ hb => simp [Q014Translation.SimpleTy.code,truth,hb]

theorem streamFalse (a : Q014Translation.SimpleTy) :
    truth (Q014Translation.streamCode a) inhabitedData = false := by
  have live := simpleTrue a Nat.succ (push inhabitedData false) (fun _ => rfl)
  simp [Q014Translation.streamCode,truth,live,push]

/-- Even other recursive types inside the derivation cannot supply a stream with only this endomorphism. -/
theorem noUnseededProducer (a : Q014Translation.SimpleTy) :
    ¬ Positive.HasType [.arr (Q014Translation.streamCode a) (Q014Translation.streamCode a)] m
      (Q014Translation.streamCode a) := by
  intro typed
  have bad := sound typed inhabitedData (by
    intro i t loc
    cases i with
    | zero => simp at loc; subst t; simp [truth,streamFalse]
    | succ i => simp at loc)
  rw [streamFalse] at bad
  contradiction

end Problem5.Work.Q058StreamOrigin
