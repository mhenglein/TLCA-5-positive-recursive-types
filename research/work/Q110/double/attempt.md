# Testing a double application

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7684713735).
Base 489b9bc. Let U = λg y.g (λz.g (g (y z))) and I = λv.v.
Test (λx.x (x I)) U. The left lambda needs seven nodes, U needs
twelve, and the root application adds one. Try the positive assignment
R = μX.o→X, G = R→R, U : G→G. Contrast the callback with Q119Iteration:
the argument y is now called. Test an actual polymorphic typing before
inferring any obstruction. If that fails, inspect the shared input for
the two instances and the output forced by the inner call. A search
miss is inconclusive.

## Argument for review

Put G = R → R. The recursive type R unfolds to o → R. In the source,
take g : G, y : R, z : o. Then y z, g (y z), and g (g (y z)) have
type R. The abstraction in z folds back to R. Thus U : G → G and
the client applies this endomorphism twice to I : G.

In an arbitrary Fω derivation, expose the generic type D assigned to g
inside U. The client uses a single declaration of x. The first use
needs I at an instance of D. The second use needs x I at another
instance of D. Crucially, the latter term has the type of an output of
the same callback. Its input therefore comes from the generic type Y
of y. The proof preserves this origin through every constructor rule,
including generalizations around the result of x I.

Write D up to conversion as a prefix of universals followed by A → B.
The case with no arrow is impossible by the earlier zero-spine argument:
an ambient terminal head cannot support a generic call, and a quantified
terminal head cannot type I after ambient substitution. Count arrows on
the right spines of A and B, skipping universals, and call these counts
s and t. The following cases are exhaustive.

* If A ends at a variable of the outer prefix of D, open that prefix
  at fresh variables in the second instance. Its input has exactly s
  arrows with a rigid terminal head. The origin of x I gives a
  well-kinded substitution taking Y to this same input up to conversion.
  Apply that substitution to the typing of the original body of U.
  In g (y z) the call y z has only s − 1 arrows left, whereas every
  argument to g still requires at least s. This is impossible.
* Otherwise the generic domain is rigid at the generic calls. The call
  g (λz.g …) gives t + 1 ≤ s. If B ends at an ambient variable, g (g …)
  gives s ≤ t. If B ends at an outer or internal quantified variable,
  the identity at the first instance gives s ≤ t instead.

All references are to the same raw subject. No eta or beta replacement
of the term occurs in the target argument. The additional use of y as
an operator is what distinguishes this example from the iterates in
Q119Iteration. The original 24-node proof used a separate supplied
lambda to force consumption of an arrow. The new argument obtains it
from the type of the inner result. This yields an upper bound only.
