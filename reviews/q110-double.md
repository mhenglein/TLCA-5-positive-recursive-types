# Independent review of the double application

The reader examined the ordinary argument before the formal source at
f58899b and checked the namespace change at 26511d0. The reviewed
expression has 7 + 12 + 1 nodes. R = μX.o→X and G = R→R give the
callback type G→G, the identity type G and the left abstraction
type (G→G)→G. The reader found the original subject and scope intact.

The central question was which result has the second domain origin.
The reader followed suppliedInstance from the first argument I,
appInputsAt and domainAt from the other use, and returned on the
actual typing of x I. The result tracked is exactly the argument to
the outer occurrence of x. Generalization, instantiation and conversion
are handled both around the calls and in the declaration analysis.
The zero-arrow case and all four input and output head cases were
covered. A prefix-bound input forces the one-arrow deficit at g (y z).
In the other cases the two gaps or the identity supply the needed
bounds. The verdict was sound for unrestricted Curry Fω, with no
minimality conclusion.

A further independent reading at 6bec816 confirmed the exact 18-node
subject and the higher-kind construction. The induction specializes
the same x at the nth power of S. The proof converts constructors,
leaves the pure term unchanged and covers every natural number n.
This is evidence against one proposed shortening, not a lower bound.

These were source reviews. Clean builds, kernel replays and axiom
audits were separate. See the [evidence](../research/work/Q110/double/attempt.md).
