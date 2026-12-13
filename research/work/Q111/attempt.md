# Two marked pairs of calls

[Q111 scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/113#issuecomment-7677516305).
Base 4a11790. Investigate the whole literal family with arbitrary numbers
of outer and intervening lambdas. Work in progress.

1. Recognize each of the four calls at any depth. Update the index of
   the marked binder at every lambda. Do not assume distinct subtrees.
2. Forget the indices to obtain necessary shape conditions. Enumerate
   shapes to bound the two body sizes below. Check the short ambiguous
   client shapes again with actual indices. The inner r of a peel cannot
   double as f.
3. Combine the size bounds with the three nodes for the two lambdas and
   the application. Check the remaining shapes and all their in-scope
   variable assignments. Compare the resulting list in Lean with the
   actual ordered negative certificate subjects.
4. Use the source semantic proof for each negative cycle. Show membership
   of the 24-node witness and import its two proofs. Replay and audit the
   kernel declarations. Compare the list with the original census and
   ask an independent reader to check the predicate and composition.

An interrupted check is unknown. The unrestricted minimum stays separate.
