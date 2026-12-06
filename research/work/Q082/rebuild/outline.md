# Head-redex reconstruction outline

## Target

Retain the literal outer term `C[(λx.b) W]` with selected closed supplier
`W`, where `W` contains a beta-redex on its head spine. Prove a same-term
strict System F typing under the positive source judgment and the producer-only
two-head bound, or isolate the exact missing premise.

## Route under test

The existing `Q080DelayedOriginal.delayedOriginal` theorem reconstructs the
outer redex once it has three inputs. It needs a `PackageCaller` for the
selected declaration, a uniform strict typing for `W` at a finite prefix of
that declaration, and a route from the selected operand to its first input.
For head-normal `W`, `Q080DelayedHeads.headRoute` supplies the route and
`Q081FiniteArguments` supplies the value typing. A head redex can use the same
route if its result class exposes a selected producer, but the result class may
also be a neutral application output. This is the first graph obligation.

## First proof slice

1. Define a generic target lemma for an erased inner redex. If `B` has a
   uniform strict type under every ambient context and `U` has a proper type,
   then `(λz.B) U` has the type of `B` on the unchanged syntax.
2. Define the analogous forwarding lemma with a fixed proper type for `z`.
3. Instantiate both lemmas for the two live controls
   `(λz.I) K` and `(λz h.h z) I` and check their complete outer subjects.
4. Try to recover the outer package route from the literal producer laws. If
   the route cannot be derived from the two-head and selection premises, record
   that as the remaining general graph gap instead of treating a direct control
   as a universal theorem.

## Validation

Build the new Lean module directly, run `leanchecker`, replay the graph controls
with Python 3.12, and record the exact theorem scope and any unproved route
premise in `attempt.md`.
