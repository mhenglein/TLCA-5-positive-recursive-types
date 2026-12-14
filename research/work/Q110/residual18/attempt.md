# The 25 remaining terms at size 18

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7685227907)
at e91ab04. Match these subjects to the last stage of the size-18
experiment. Try direct unrestricted typings of the original syntax.
For the repeated application cases, type one callback at a single
polymorphic declaration with an instance at each step. Try endpoint
types parametrized by a constructor that moves a leading arrow between
two consecutive instances. Test the 18-node control separately.
For cases with no identity seed, choose the seed type from the first
instance. Use a pointwise list theorem, closure and size checks. No
failure of proof search entails a separation. No claim of coverage.

## Candidate 5

[Expanded scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7685268603).
Instead of seeking more typings, test separation of the fifth term.
Keep the origin of y from the first call as in C182. This time the
seed is a variable. For a fixed generic input length s, the argument
λz.y forces the length v of y below s. If v can grow by specializing
the declaration, the generic call y (...) must consume one of v.
If it cannot grow, the output cannot be the next input. A terminal
head bound by the prefix of g gives the earlier rigid contradiction.
