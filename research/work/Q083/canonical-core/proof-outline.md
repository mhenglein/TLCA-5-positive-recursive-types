# Two independent links in the canonical projection test

Coordinator on [issue 85](https://github.com/mhenglein/positive-recursive-types/issues/85), starting at `babbf5301b130bea353fe04d0188a2ef0b2c7f57`.

For closed h let M = (λk. feed n ((k h) I)) K. The retained term is F = feed n h. The fixed-input theorem identifies their Fω typings at each result. Assume M has a closed positive typing and no Fω typing. The target is a pair of vertex-disjoint directed links in M's least producer-only graph. One link runs from the outer lambda to K. The other must survive deleting those two producers.

1. Give syntax sites four labels. Distinguish the outer lambda, the projection K, its second lambda, and the rest. Every site of h and each of the n retained identities has the fourth label. Verify all annotation laws, including literal binder lookup in the arbitrary closed h. Use leastness to read these labels on M's vertices.
2. Starting from M's own annotation, read the arrows of the two calls of k. The first binds h and the second returns exactly h's label. Rebuild F on the same vertex set using only fourth-label producers. Carry the retained applications and their original argument occurrences. Drop the unused k from the environments of closed subterms.
3. If F has no Fω type, its restricted annotation must contain a link with distinct endpoints. Source positivity supplies the arrow realization. Lift this link back while retaining its two endpoint labels. The outer redex also links to K, since the body of K returns its first binder.
4. Test n=0, larger feeds, and a graph with many edges sharing one vertex. The separate graph predicate requires four different endpoints. The criterion alone asserts no Fω exclusion. If the projection proof goes through, combine it with the complete representation, retaining the scope of its explicit operator.
