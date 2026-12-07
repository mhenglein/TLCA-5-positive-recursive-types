import Problem5.Work.Q104RigidReserve
import Problem5.Work.Q103JointFamily
import Problem5.Work.Q006Confluence
import Problem5.Syntax
import Problem5.Positive
import Problem5.Omega
import Problem5.Target
namespace Problem5.Work.Q109GapSpines
open Omega Q103JointFamily
open Q104RigidReserve (SeedShape)
open Q006Confluence (arrInjective arrNotAll allNotArr allBinderKind)
/-- A completed application of a designated operator under n leading lambdas. -/
inductive Output : Nat → Nat → Term → Prop where
  | call : Output i 0 (.app (.var i) arg)
  | binder : Output (i+1) n b → Output i (n+1) (.lam b)
/-- Somewhere in the actual raw term an application of the operator consumes
    an output of the same operator with n extra leading lambdas. -/
inductive Gap : Nat → Nat → Term → Prop where
  | use : Output i n arg → Gap i n (.app (.var i) arg)
  | binder : Gap (i+1) n b → Gap i n (.lam b)
  | fn : Gap i n f → Gap i n (.app f x)
  | arg : Gap i n x → Gap i n (.app f x)
end Problem5.Work.Q109GapSpines
