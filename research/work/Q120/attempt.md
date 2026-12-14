# Classifying the 18-node minimizers

[Scope and validation plan](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/124#issuecomment-7692443859)
at 5e630d3cceac914ec893e0c6ef82e2e88e24dc7f on 14 December 2026.
The [route](../../questions/Q120.md) separates the direct cases from
coverage. Use the unchanged [size-17 lower bound](../../claims/C180.md).
No new search at smaller sizes is needed to prove that any closed
size-18 separator is least.

## The 25 direct cases

[Result](../../claims/C184.md) · [Review](../../../reviews/q120-direct.md)

The same pinned Lean 4.33.1 toolchain checks all 25 without the
generated lower-bound tables. From the repository root run

```sh
(
  cd formal || exit 1
  export LEAN_NUM_THREADS=1
  lake build Problem5.Work.Q120Residual || exit 1
  for name in Pair Strict Schemes Residual; do
    lake env leanchecker "Problem5.Work.Q120$name" || exit 1
  done
  lake env lean --stdin <<'LEAN'
import Problem5.Work.Q120Residual
open Problem5.Work
#check Q120Pair.pair
#check Q120Residual.answer
#print axioms Q120Pair.positive
#print axioms Q120Pair.noOmega
#print axioms Q120Pair.pair
#print axioms Q120Strict.strict
#print axioms Q120Schemes.typable
#print axioms Q120Residual.exactLists
#print axioms Q120Residual.counts
#print axioms Q120Residual.classify
#print axioms Q120Residual.answer
LEAN
)
```

All four modules compiled and passed kernel replay. The new positive
derivation uses propext. The unrestricted exclusion, strict typing,
scheme typing and classification by target or identity with a witness
use propext and Quot.sound. The pair theorem and equivalence for the
list additionally use Classical.choice. Neither the partition equality
nor the counts and distinctness theorem uses any axiom. The initial
build corrected an open-namespace directive and an identifier reserved
by Lean. No mathematical case was dropped.

## Coverage route

Start from the published size-18 scan, reproduce its ordered digest,
then construct the generator and a sound certificate checker inside
Lean. Test the actual Boolean premise by executing Lean. Use an
independent enumeration by prefix words and binder positions with
different graph and traversal algorithms, including a 17-node control.
Compare whole sets before trusting counts. Kernel-check a separate
target table for the common output, including equality to the syntax
used by the certificates.

For a possible kernel replay of generation, first try uniform
classification by shape. If the context has only projections, bottom
and constant functions returning members of this family, application
of one member to another stays in the family. Test how many shapes
this covers. For the rest, try small kernel decisions on groups of
shapes, with separate negative evidence and the target proofs.
A resource limit on a pilot has no mathematical force.

## Named derivations

The [named check](../../../formal/Problem5/Work/Q120Named.lean) gives
the two positive proofs using a single named recursive binder X and
the literal replacement in o → X. It rules out any named Fω assignment
for each of the two displayed spellings via [C140](../../claims/C140.md).
Both spellings encode to the specified terms under every surrounding
name list. For every closed subject, an indexed Fω typing also gives a
named derivation of a representative of the same α-class. See the
[source comparison](names.md).

Choose fresh natural numbers in separate namespaces for term and type
binders. Under a binder push its name on the valuation of indices. Use
paired binder stacks to show that changing the choice of fresh names
gives α-equivalent constructors, even after a renaming of indices.
Derive literal capture-free instantiation up to that α relation.
Translate kinding and then each rule of the typing derivation. At
generalization, transport the whole term context under the fresh
constructor variable. For a closed subject, check equality of its term
code independently of every ambient term environment. Use C140 in
the other direction. This test concerns the precise assignments used
here and leaves the broader source-comparison records untouched.

For the source comparison, use the named type grammar, signed
occurrences and validity of Q007. Allow explicit α-renaming. Check
capture-free replacement in a fold or unfold by a derivation, since a
naive textual substitution into a nested μ can capture a free name.
Translate each such assignment to the unchanged indexed positive
judgment. An injection from names to indices suffices to track signs,
with a separate absence lemma for shadowed names. In the other
direction only W and V are needed. Exhibit their named derivations
directly. Combine the two directions actually needed for separation
with the target correspondence on closed terms. The indexed theorem
remains the main statement.

## Result of the two enumerations

[C185](../../claims/C185.md) establishes the classification by a
computer-assisted proof. The [full evaluation](coverage.md) passed
all 176 splits. A second enumeration from prefix words agreed on
the whole set of 30,985 terms after the graph tests. The direct
list above accounts for both minimum separators. Lean proves that
each other member of the common set has an Fω typing. The first
traversal used an executable to evaluate the finite premise.

## Independent kernel proof

[C186](../../claims/C186.md) closes the proof in the kernel. The
[second traversal](kernel.md) uses stronger uniform typing tests on
shapes and splits large lists into pieces. Lean checks the literal
list equalities and validates every certificate. The resulting theorem
also proves the lower bound again. A smaller least closed separator
could be padded by unused lambdas. Its original tests still hold, and
neither W nor V can be produced this way. This route does not
require the finite tables below size 18.

[Unconditional theorem](Q120Complete.lean) · [Review](../../../reviews/q120-kernel.md) ·
[Open follow-up](../../questions/Q120.md#evidence-and-next-question)
