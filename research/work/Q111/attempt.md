# Two marked pairs of calls

[Q111 scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/113#issuecomment-7677516305).
Base 4a11790. Investigate the whole literal family with arbitrary numbers
of outer and intervening lambdas. Completed. See the final replay below.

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

## Predicate and proof

The [predicate](../../../formal/Problem5/Work/Q111Literal.lean) requires
a closed term consisting of k leading lambdas followed by (λf.c) (λg.b).
The client c must contain both f (λv.v) and f (λr.r U). The callback b
must contain both g (g V) and g (λz.g W). U, V and W are arbitrary.
Following a lambda increments the index of the marked binder. Following
an application visits both children, including those of a matched call.
For example, the final call in g (λz.g (g W)) can supply the inner call
of the zero gap while the first two calls supply the one gap.

The shape test forgets variable indices. Induction proves that each
actual match remains a possible match. No callback shape works below
eight nodes. No client shape works below seven. At a total below 24
the callback and three outer nodes leave at most twelve for the prefix
and client. So a candidate client has at most six variables in scope
at its root, including f. The two ambiguous sizes seven and eight have
no legal filling, even at this maximum depth. In f (λr.r I), for
example, the inner call acts on r instead of f.

The body sizes must therefore be 9+i and 8+j with k+i+j ≤ 3. The
`covered` theorem uses all these triples. It proves membership for every
closed term in the specified family below 24. The original census
places the patterns by position and checks an independent count by
recognition flags. The ordered compact JSON terms, one per line with
trailing newlines, have SHA-256
`25006f3bbe17ce70f2c45e5786236b9473496390401dbb6fd8369b7d8e0e16cb`.
This digest pins this replay order. The old census used sets.

## Reproduction

Use a clean checkout with no existing formal/.lake, Python 3.12 and
Lean 4.33.1. The script uses Lake's build cache if present. Run from
the project root with a fresh output directory outside the checkout.

```sh
work=$(mktemp -d)
python3.12 -B research/work/Q111/check.py "$work/literal"
```

The [runner](check.py) reuses Q112's graph certificate generator.
Each of the four parts has 267 proof subjects. The [combined proof](Q111Minimum.lean)
requires equality in order with the entire Lean family. The graph
argument concerns arbitrary positive typings, with no bound on type
size. Neither the digest nor the counts supply a logical premise.

## Completed replay

The fresh worktree at 8b510ad started without a formal/.lake directory.
The 124-job build passed. Kernel replay passed for Q111Literal,
Q110Identity, Q112GraphThirteen, all four parts and Q111Minimum.
The generated sources matched the earlier ordered export byte for byte.
The seven axiom checks gave the following results.

| Declarations | Axioms |
|---|---|
| callbackSize, clientSize, covered | propext, Quot.sound |
| exactList | propext |
| attained, excluded, minimum | propext, Classical.choice, Quot.sound |

The replayed `excluded` theorem has just family membership and the
strict size bound as hypotheses. The combined `minimum` uses the actual
witness and gives both the existence of a separator and a lower bound
on **every positive** term in the family. This settles Q111. It leaves
open terms that do not exhibit all four calls at these two binders.
