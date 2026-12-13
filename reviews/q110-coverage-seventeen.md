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
