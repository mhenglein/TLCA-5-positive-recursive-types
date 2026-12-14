# Independent review of the six-node operator

A separate reader checked the plan and the source at 1368e8d. They
found no counterexample or scope defect. The reader traced the exact
target result through both application positions, intervening lambdas,
generalization, instantiation and conversion. Closing the erased
operand adds the context depth to the source environment length. Only
the intervening binders count as locals. The tests shift under lambdas
inside the operand, so a call to a fresh binder does not suffice.

The reader checked all three ordered application splits of the
five-node body. The two-node pair is covered even when its argument
is open. The index j + 1 in the remaining body refers to a prefix
parameter because j < k. The projection test is syntactic. It does
not exclude all beta-equivalent operands. The seven-node corollary
concerns the operator when the whole term is an application. There is
no existence claim for this form.

This was a source review. The clean build, kernel replay and axiom
readback were separate checks.
