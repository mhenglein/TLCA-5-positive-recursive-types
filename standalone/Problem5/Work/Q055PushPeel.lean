import Problem5.Work.Q039LinearExpansion
import Problem5.Positive
import Problem5.Work.Q031FixedObserver
import Problem5.Syntax
import Problem5.Omega
import Problem5.Target
namespace Problem5.Work.Q055PushPeel
section Target
open Omega
end Target
open Q031FixedObserver
section Source
open Positive
abbrev atom := Ty.var 0
abbrev R := Ty.mu (.arr (.var 1) (.var 0))
abbrev step := Ty.arr R R
end Source
section Iterators
open Omega
end Iterators
namespace Shared
open Omega
local macro "kind_check" : tactic =>
  `(tactic| repeat' first | exact HasKind.var rfl | apply HasKind.all | apply HasKind.arr
                          | apply HasKind.abs | apply HasKind.app)

local macro "project_type" : tactic =>
  `(tactic| repeat' first | exact Conv.refl | apply Conv.all | apply Conv.arr
                          | exact Conv.trans (.app .beta .refl) .beta)

end Shared
end Problem5.Work.Q055PushPeel
