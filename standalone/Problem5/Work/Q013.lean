import Problem5.Positive
import Problem5.Syntax
import Problem5.Omega
import Problem5.Target
namespace Problem5.Work.Q013
open Omega
def renameTerm (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .app f a => .app (renameTerm r f) (renameTerm r a)
  | .lam b => .lam (renameTerm (upRen r) b)
def substTerm (s : Nat → Term) : Term → Term
  | .var i => s i
  | .app f a => .app (substTerm s f) (substTerm s a)
  | .lam b => .lam (substTerm (fun | 0 => .var 0 | i+1 => renameTerm Nat.succ (s i)) b)
/-- Full one-step pure beta reduction, with capture-avoiding substitution. -/
inductive Beta : Term → Term → Prop where
  | root : Beta (.app (.lam b) a) (substTerm (fun | 0 => a | i+1 => .var i) b)
  | lam : Beta b b' → Beta (.lam b) (.lam b')
  | left : Beta f f' → Beta (.app f a) (.app f' a)
  | right : Beta a a' → Beta (.app f a) (.app f a')
end Problem5.Work.Q013
