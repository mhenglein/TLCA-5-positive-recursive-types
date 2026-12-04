import Problem5.Syntax

namespace Problem5.Positive

inductive Ty where
  | var (index : Nat)
  | arr (dom cod : Ty)
  | mu (body : Ty)
  deriving DecidableEq, Repr

def Ty.rename (r : Nat → Nat) : Ty → Ty
  | .var n => .var (r n)
  | .arr a b => .arr (a.rename r) (b.rename r)
  | .mu b => .mu (b.rename (upRen r))

def Ty.subst (s : Nat → Ty) : Ty → Ty
  | .var n => s n
  | .arr a b => .arr (a.subst s) (b.subst s)
  | .mu b => .mu (b.subst (fun | 0 => .var 0 | n+1 => (s n).rename Nat.succ))

def unfoldBody (body : Ty) : Ty :=
  body.subst (fun | 0 => .mu body | n+1 => .var n)

/-- All occurrences of index i have the requested sign. Missing occurrences are allowed. -/
def sameSign (i : Nat) (positive : Bool) : Ty → Bool
  | .var n => n != i || positive
  | .arr a b => sameSign i (!positive) a && sameSign i positive b
  | .mu b => sameSign (i+1) positive b

def valid : Ty → Bool
  | .var _ => true
  | .arr a b => valid a && valid b
  | .mu b => valid b && sameSign 0 true b

/-- Fold and unfold change the assigned type of the same term. -/
inductive HasType : List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → valid a = true → HasType g (.var i) a
  | lam : valid a = true → HasType (a :: g) m b → HasType g (.lam m) (.arr a b)
  | app : HasType g f (.arr a b) → HasType g u a → HasType g (.app f u) b
  | fold : valid (.mu b) = true → HasType g m (unfoldBody b) → HasType g m (.mu b)
  | unfold : HasType g m (.mu b) → HasType g m (unfoldBody b)

def Typable (m : Term) : Prop := ∃ g a, (∀ t ∈ g, valid t = true) ∧ HasType g m a

theorem identityTyping : HasType [] Term.identity (.arr (.var 0) (.var 0)) :=
  .lam rfl (.var rfl rfl)

theorem rejectsNegative : valid (.mu (.arr (.var 0) (.var 1))) = false := rfl

theorem allowsDoubleNegative : valid (.mu (.arr (.arr (.var 0) (.var 1)) (.var 1))) = true := rfl

theorem unfoldsUnderBinder :
    unfoldBody (.mu (.arr (.var 1) (.var 2))) =
      .mu (.arr ((Ty.mu (.mu (.arr (.var 1) (.var 2)))).rename Nat.succ) (.var 1)) := rfl
end Problem5.Positive
