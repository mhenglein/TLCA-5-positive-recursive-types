# Q022 · Observing callbacks and a shared answer type

5 December 2026, translation chat. Base `7a5891a1f617f7e22e0dc5eb36b2db10c71a1df3`.

## Exact inputs and conclusions

Test whether both calls `y v` and `v y` on the same bound argument force a bad identity domain. In particular, test the interface `(A→Q)→Q` with exactly the same Q at both positions. Allow any well-kinded proper constructors in any finite kind context.

## Route

1. Normalize the proposed identity domain and output. A rigid input permits only vacuous generalizations up to conversion (Q017). Count nodes, ignoring variable indices and kinds. Every vacuous binder increases the count by one. A proper subtree cannot be the whole tree. This should reject every displayed interface, independently of A and Q.
2. Try the opposite target construction. Write N(T)=T→Q and give previously constructed callbacks the schemes S(n)=∀X.Nⁿ(X). Inside a later callback, specialize earlier values at different tails, while keeping the new parameter at a single monotype. Acyclic definitions permit an increasing rank, even when the term uses an earlier value in both directions. Test actual let binding, both callback positions, binary joins and a literal supplied identity.
3. Give a positive derivation or a replayable positive graph for the literal test. Check explicitly which input the target gives I. Distinguish a rejection conditional on a domain shape from impossibility of every domain.

## Falsification and review

Compare finite generated callback graphs against the independent Q004 checker, including a term with a cyclic graph made entirely of vertices that are both lambda results and function operands. Kernel-check the universal target argument. The remaining obligation is whether an operator can force the shared-answer obstruction in all its arrow typings.

## Checked outcome

The source fold and both target results hold. The first circuit proof applied a rank to each let-bound callback. Extending it to a nested captured y required a different declaration for the intermediate function c. Giving c type (S₁→Q)→Q makes its new z polymorphic. This supports every observation tree on z and y. The exact grammar, the finite graph results and the case in which both uses of c would have to share a declaration are in the [completed attempt](attempt.md).
