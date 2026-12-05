import Problem5.Work.Q023Normalization
import Problem5.Work.Q010
import Problem5.Controls

namespace Problem5.Work.Q049KCycle

open Omega Q020Spine

/-- Each edge uses the actual K. Its derivation may use any term context. -/
inductive Chain (d : List Kind) : Ty → Nat → Ty → Prop where
  | empty (a : Ty) : Chain d a 0 a
  | step : Chain d a n b → HasType d g Term.kestrel (.arr b c) → Chain d a (n+1) c

private theorem leadingRename (m : Term) (r : Nat → Nat) :
    leadingLambdas (Q013.renameTerm r m) = leadingLambdas m := by
  induction m generalizing r with
  | var | app => rfl
  | lam b ih => simp only [Q013.renameTerm,leadingLambdas,ih]

/-- Applying the same K adds one actual leading lambda while preserving the arrow result. -/
theorem advance (hk : HasType d original Term.kestrel (.arr a b)) (valid : Q015Reduction.Good d g)
    (hm : HasType d g m a) : HasType d g (.lam (Q013.renameTerm Nat.succ m)) b := by
  have closed : Q001Basis.InScope 0 Term.kestrel := by change 1 < 2; decide
  have atG : HasType d g Term.kestrel (.arr a b) :=
    Q001Basis.restrictTerm hk closed (fun _ impossible => by omega)
  exact Q015Reduction.subjectReduction (.app atG hm) valid
    (Q013.Beta.root (b := .lam (.var 1)) (a := m))

theorem chainRaises (chain : Chain d a n b) (valid : Q015Reduction.Good d g)
    (hm : HasType d g m a) :
    ∃ z, HasType d g z b ∧ leadingLambdas z = leadingLambdas m + n := by
  induction chain with
  | empty => exact ⟨m,hm,rfl⟩
  | step _ hk ih =>
    obtain ⟨z,hz,e⟩ := ih
    exact ⟨_,advance hk valid hz,by simp only [leadingLambdas,leadingRename,e]; omega⟩

/-- Constructor kind is arbitrary. The open seed x:a also works when a has no closed inhabitant. -/
theorem noCycle (cycle : Chain d a n a) (positive : 0 < n) : False := by
  have ka : HasKind d a .star := by
    generalize e : n = k at cycle positive
    cases cycle with
    | empty => omega
    | step _ hk => cases Q012.resultKind hk with | arr _ cod => exact cod
  have valid : Q015Reduction.Good d [a] := by
    intro i u entry
    cases i with
    | zero => simpa using (Option.some.inj entry ▸ ka)
    | succ i => simp at entry
  obtain ⟨bound,maximal⟩ := Q023Normalization.uniformLeadingLambdaBound ka
  have iter (k : Nat) : ∃ m, HasType d [a] m a ∧ k ≤ leadingLambdas m := by
    induction k with
    | zero => exact ⟨.var 0,.var rfl ka,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨m,hm,lower⟩ := ih
      obtain ⟨z,hz,e⟩ := chainRaises cycle valid hm
      exact ⟨z,hz,by omega⟩
  obtain ⟨z,hz,over⟩ := iter (bound+1)
  have upper := maximal hz
  omega

theorem noEndomorphism : ¬ HasType d g Term.kestrel (.arr a a) :=
  fun h => noCycle (.step (.empty _) h) (by decide)

def tower (a : Ty) : Nat → Ty
  | 0 => a
  | n+1 => .arr (.all .star (.var 0)) (tower a n)

private theorem towerKind (h : HasKind d a .star) (n : Nat) : HasKind d (tower a n) .star := by
  induction n with
  | zero => exact h
  | succ n ih => exact .arr (.all (.var rfl)) ih

/-- Arbitrarily long finite sequences exist when their end types may differ. -/
theorem finitePaths (h : HasKind d a .star) (n : Nat) : Chain d a n (tower a n) := by
  induction n with
  | zero => exact .empty a
  | succ n ih =>
    have kind := towerKind h n
    exact .step ih (g := []) (.lam kind (.lam (.all (.var rfl)) (.var rfl kind)))


def stream := Positive.Ty.mu (.arr (.var 1) (.var 0))

theorem positiveEndomorphism : Positive.HasType g Term.kestrel (.arr stream stream) :=
  .lam rfl (.fold (b := .arr (.var 1) (.var 0)) rfl (.lam rfl (.var rfl rfl)))

theorem numeralControl : Positive.HasType [] Term.twoTwoK (.arr stream stream) ∧
    Omega.Typable Term.twoTwoK := ⟨Controls.twoTwoKPositive,Q010.twoTwoKTypable⟩

end Problem5.Work.Q049KCycle
