# Every client of the captured erasing supplier

For every b and U, the unchanged λy a.(λx.b) (λp.(λz.y) U) has a proper strict System F typing if the whole term is positive, has at most two conflicting heads, and selects the supplied operand. The theorem puts no condition on how b uses x. It covers bare occurrences, nested calls, several arguments, and redexes. The two external variables may be used by either b or U. [Checked statement and graph lemma](../../../../formal/Problem5/Work/Q091CapturedClient.lean)

The graph lemma applies to any conflicting producer of a positive term with at most two such heads. After removing that producer, use all the originally selected classes as demands. Selection is preserved in both directions. At most one original conflict remains, and positivity rules out a link from it to itself. This gives the split needed to compile the arbitrary client.

When the supplier's own parameter p is selected, x gets a polymorphic scheme. Its inputs accept a fixed number of arbitrary arguments, enough for every call in U. The captured y has type ∀X.X and can supply the required result in its actual scope. When p is unselected, x gets a one-argument package. The typing of U in both cases checks the entire internal redex. [Client environment](../../../../formal/Problem5/Work/Q080DelayedTyping.lean) · [Local synthesis](../../../../formal/Problem5/Work/Q081FiniteArguments.lean)

The independent checker finds 20 one-way terms requiring recursion with clients outside the iteration family. It recomputes selection and links after deleting each actual conflicting producer. Six additional checks exercise an unselected parameter, an unselected operand and a negative source cycle. The theorem still assumes the two enclosing lambdas and the displayed supplier syntax. Arbitrary surrounding contexts may constrain captured declarations. [Next question](https://github.com/mhenglein/positive-recursive-types/issues/93)

```sh
python3 -E -B research/work/Q091/arbitrary-client/check_graphs.py
python3 scripts/check_formal.py
```
