import Problem5.Positive
import Problem5.Syntax
import Problem5.Omega
import Problem5.Target
namespace Problem5.Work.Q007
open Problem5
open Problem5.Positive
namespace Named
inductive Ty where
  | var (name : Nat)
  | arr (dom cod : Ty)
  | mu (name : Nat) (body : Ty)
  deriving DecidableEq, Repr
def sameSign (name : Nat) (positive : Bool) : Ty → Bool
  | .var other => if name = other then positive else true
  | .arr a b => sameSign name (!positive) a && sameSign name positive b
  | .mu binder body => if name = binder then true else sameSign name positive body
def valid : Ty → Bool
  | .var _ => true
  | .arr a b => valid a && valid b
  | .mu name body => valid body && sameSign name true body
namespace NamedSubst
def subst (name : Nat) (replacement : Ty) : Ty → Ty
  | .var other => if name = other then replacement else .var other
  | .arr a b => .arr (subst name replacement a) (subst name replacement b)
  | .mu binder body =>
      if name = binder then .mu binder body
      else .mu binder (subst name replacement body)
def unfold (name : Nat) (body : Ty) : Ty :=
  subst name (.mu name body) body
end NamedSubst
inductive HasType : List Nat → List Ty → Term → Ty → Prop where
  | var {env : List Nat} {g : List Ty} {i : Nat} {a : Ty} :
      g[i]? = some a → valid a = true → HasType env g (.var i) a
  | lam {env : List Nat} {g : List Ty} {a b : Ty} {m : Term} :
      valid a = true → HasType env (a :: g) m b →
      HasType env g (.lam m) (.arr a b)
  | app {env : List Nat} {g : List Ty} {a b : Ty} {f u : Term} :
      HasType env g f (.arr a b) → HasType env g u a →
      HasType env g (.app f u) b
  | fold {env : List Nat} {g : List Ty} {name : Nat} {body : Ty} {m : Term} :
      valid (.mu name body) = true →
      HasType env g m (NamedSubst.unfold name body) →
      HasType env g m (.mu name body)
  | unfold {env : List Nat} {g : List Ty} {name : Nat} {body : Ty} {m : Term} :
      HasType env g m (.mu name body) →
      HasType env g m (NamedSubst.unfold name body)
end Named
end Problem5.Work.Q007
