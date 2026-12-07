import Problem5.Work.Q103JointFamily
import Problem5.Work.Q055PushPeel
import Problem5.Work.Q020Spine
import Problem5.Work.Q006Confluence
import Problem5.Work.Q001Basis
import Problem5.Syntax
import Problem5.Positive
import Problem5.Omega
import Problem5.Target
namespace Problem5.Work.Q104RigidReserve
open Omega Q055PushPeel Q103JointFamily
open Q020Spine (BetaNormal arrowSpine)
open Q006Confluence (arrInjective arrNotAll)
open Q001Basis
/-- Strip v leading lambdas. The remaining term has u ordinary arguments
    at the designated seed variable; the arguments themselves are arbitrary. -/
inductive SeedShape : Nat → Nat → Nat → Term → Prop where
  | seed : Calls i u m → SeedShape i u 0 m
  | binder : SeedShape (i+1) u v m → SeedShape i u (v+1) (.lam m)
end Problem5.Work.Q104RigidReserve
