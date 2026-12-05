import Problem5.Work.Q078IdentityOriginal
import Problem5.Work.Q068OneWayGraph

namespace Problem5.Work.Q078IdentityControl
open Q039LinearExpansion (Context redex)
open Q043ConsumerSets (SystemF Proper)
open Q068OneWayBoundary (body before after collector requested)
open Q078IdentityOriginal

private abbrev outer := Context.lam (.lam .hole)

example : ∃ t, Proper [] t ∧ SystemF [] [] before t :=
  identityOriginal (b := body) outer Q068OneWayBoundary.beforePositive
    Q068OneWayGraph.atMostTwo Q068OneWayGraph.operandSelected

example : ∃ t, Proper [] t ∧ SystemF [] [Q048OpenTails.packageTy 0,Q048OpenTails.packageTy 0]
    (redex body Term.identity) t :=
  identityOpen outer Q068OneWayBoundary.beforePositive Q068OneWayGraph.atMostTwo
    Q068OneWayGraph.operandSelected

example : SystemF [] [] after requested := Q068OneWayBoundary.afterStrict
example : ¬ Omega.HasType d [] before (.arr Q027NormalTest.P (.arr collector t)) :=
  Q068OneWayBoundary.beforeRejects

end Problem5.Work.Q078IdentityControl
