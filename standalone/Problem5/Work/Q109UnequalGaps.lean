import Problem5.Work.Q109GapSpines
import Problem5.Work.Q013
import Problem5.Work.Q031FixedObserver
import Problem5.Work.Q055PushPeel
import Problem5.Work.Q104RigidReserve
import Problem5.Syntax
import Problem5.Positive
import Problem5.Omega
import Problem5.Target
namespace Problem5.Work.Q109UnequalGaps
open Omega Q109GapSpines
open Q031FixedObserver
open Q055PushPeel
open Q104RigidReserve (SeedShape)
/-- Keep the callback unspecialized and contract only its captured K.
    The indices refer to the immediate context [y,g,…]. -/
def capturedBody := Term.app (.var 1) (.app Term.kestrel (.app (.var 1) (.app (.var 1) (.var 0))))
def gapBody := Term.app (.var 1) (.lam (.app (.var 2) (.app (.var 2) (.var 1))))
/-- Hold the duplicating f-redex in place after supplying the two outer operators.
    Under f,x,a the argument of the peel lambda is the third enclosing variable. -/
def sharingBody := Term.app (.app (.var 0) (.lam (.app (.var 0) (.var 3))))
  (.app (.app (.var 0) Term.kestrel) (.var 1))
def held := Term.lam (.lam (.app (.lam sharingBody) (.lam (.lam capturedBody))))
theorem exposeGaps : Q013.Beta capturedBody gapBody := .right .root
theorem twoGaps : Gap 1 0 gapBody ∧ Gap 1 1 gapBody :=
  ⟨.arg (.binder (.use .call)),.use (.binder .call)⟩
open Q013 (Beta)
end Problem5.Work.Q109UnequalGaps
