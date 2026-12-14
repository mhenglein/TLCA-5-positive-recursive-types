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

## Formal evidence

The strict System F search in [infer.py](../strict-sixteen/infer.py)
returned no certificate for N. The unrestricted exclusion uses no
search result. The [first module](../../../../formal/Problem5/Work/Q110Double.lean)
proves closure, size, positive typing and the relation between the
two domains. The [second](../../../../formal/Problem5/Work/Q110DoubleBound.lean)
specializes the original callback premise and proves the contradiction
for every derivation. Scope and types use the original indexed syntax.

Lean 4.33.1 passed clean builds from archives of f58899b and 26511d0.
The latter changes only the exclusion namespace to match the module
name required by the audit. On the final source 119 build jobs, two
kernel replays and the following seven readbacks passed.

| Declaration | Axioms |
| --- | --- |
| size | none |
| positive | propext |
| closed | propext, Classical.choice |
| returned, link, noOmega | propext, Quot.sound |
| separatorAt20 | propext, Classical.choice, Quot.sound |

```sh
cd formal
export LEAN_NUM_THREADS=1
lake build Problem5.Work.Q110DoubleBound
lake env leanchecker Problem5.Work.Q110Double
lake env leanchecker Problem5.Work.Q110DoubleBound
lake env lean --stdin <<'LEAN'
import Problem5.Work.Q110DoubleBound
open Problem5.Work
#print axioms Q110Double.size
#print axioms Q110Double.positive
#print axioms Q110Double.closed
#print axioms Q110Double.returned
#print axioms Q110Double.link
#print axioms Q110DoubleBound.noOmega
#print axioms Q110DoubleBound.separatorAt20
#check Q110DoubleBound.separatorAt20
LEAN
```

The next question is whether a shorter callback can force a similar
loss of one arrow while retaining the other two constraints.

## Removing one call

Let V = λg y.g (λz.g (y z)). The 18-node term (λx.x (x I)) V
has both typings. More generally, (λx.xⁿ I) V has an Fω typing
for every n, starting at n = 0. This extends the constructor trick of
[C146](../../../claims/C146.md) to a callback that applies y.

Write O = ∀X.X and S X = O → X. Use one declaration for x of type
∀T.G(T) → H(T), where T has kind * → * and

```text
G(T) = ∀X. S(T X) → T(S X)
H(T) = ∀X. S(S(T X)) → T(S(S X)).
```

For g : G(T), y : S(S(T X)), z : O we have y z : S(T X). Thus
g (y z) has type T(S X). The abstraction over z has type S(T(S X))
and the outer call at S X gives T(S(S X)). Taking T = Sⁿ makes
G(T) the polymorphic identity on Sⁿ⁺¹ X, and H(T) the corresponding
identity on Sⁿ⁺² X. Start at I and increase the exponent at each call.
There is no such conclusion here for different callback bodies.

A second clean build at 6bec816 completed 120 jobs. All three modules
passed kernel replay. The [control proof](../../../../formal/Problem5/Work/Q110DoubleControl.lean)
uses propext and Quot.sound for allIterates. The closed conjunction
bothAt18 also uses Classical.choice. In the same formal directory run

```sh
lake build Problem5.Work.Q110DoubleControl
lake env leanchecker Problem5.Work.Q110DoubleControl
lake env lean --stdin <<'LEAN'
import Problem5.Work.Q110DoubleControl
open Problem5.Work.Q110DoubleControl
#print axioms allIterates
#print axioms bothAt18
LEAN
```
