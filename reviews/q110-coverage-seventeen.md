# Review of the size-17 traversal

An independent reader checked the general lemmas against the definitions
imported at e99a55b. The reader traced closure, the absence of forbidden
spines and redexes, and the local argument condition into both children
and through lambdas. The five-node lemma applies to an arbitrary one-hole
context. It does not assume that the subterm is closed. The six-node
conclusion uses the head theorem at the first application.

The reader checked that the traversal reserves only the necessary
occurrences, that the bound for the left child uses the number of leaves
on the right and that the exact count is used in the other direction.
The prefix and operator ranges include both boundaries, with closure
excluding the bare argument when there is no prefix. A variable body
cannot be a least separator.

This first review identified a separate obligation for the 15 by 16
split proofs and their composition with C176. It found no issue with
the general proof or with the names and sizes of the C175 input tables.
The general proof alone gives no improvement to the global interval.

## Second source review

After the batch generator and final statements were written, an
independent reader checked the exact concatenation, the direct decisions
for empty splits, all 15 rows and 16 columns, and the equivalence of
the reordered tests. The reviewer traced the reduction from arbitrary
closed terms through C176 to minimality at size 17. The C175 table
proofs then apply to the same subject.

The reader flagged the lack of a separate receipt for C176. The replay
now verifies the published SHA-256 of all 27 earlier Lean sources
before using the axiom reports and replaying the named aggregate on
the pinned compiler. The source review took place before the finite
replay finished. It does not certify the finite premise.
