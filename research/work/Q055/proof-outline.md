# Q055 proof outline

Assign each unary program a pair (take, give) of natural numbers and one System F declaration ∀X. T^take(X)→T^give(X), where T(X)=D→X. Push gets (0,1), peel (1,0). Compose programs by padding the smaller of the middle heights, and instantiate their closed schemes at the appropriate shifted fresh tail. Let-bind any computed unary program by a literal lambda application; use the polymorphic declaration at every occurrence. Induct on open syntax, including abstractions that capture the surrounding function variables. Construct the positive typing independently. Test a doubler with redexes, nonlinear sharing and unbounded negative or positive intermediate stack heights. Determine exactly which ordinary higher-order binders the construction can handle.

## Higher-order test and converse

Choose independent Church numeral pairs on the two operations. Reverse the direction of a constructor-indexed step and raise both its endpoints by a fixed reserve. Match the push output and peel input at their common height. Test the zero exponents and the literal 22K subterm. For necessity at rigid-tail result types, apply at a fresh proper variable and count the arrows left on the seed variable after reduction.

## Erasing control

Retain the original erasing redex while reducing its operand. This keeps the hidden uses of the shared seed visible. In a second reduction erase that operand and recover the output constraint. Check sufficiency both at the predicted reserve and with a separate polymorphic seed that accepts any reserve. The [attempt](attempt.md) records the checked witnesses, the ordinary converses, and the remaining arbitrary-client obligation.
