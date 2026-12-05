# Q022 first attempt · Two separately supplied selectors

Coordinator, 5 December 2026. [Issue #24](https://github.com/mhenglein/positive-recursive-types/issues/24). Completed control, general forcing hypothesis open.

**Exact question.** Can the client F=λu p q h.h (u K p q) (u J p q) force the inconsistent Boolean instances found in Q021? Here K returns its first argument and J returns its second. All terms are literal pure lambda terms.

**Method.** Give u the single type P=∀X.X→X, p:P, q:Q with Q=P→P, and h:P→Q→P. In the first call instantiate u at P→Q→P, the type of K. Independently instantiate the same u in the second call at P→Q→Q, the type of J. Both calls accept the same p and q in the same environment, returning P and Q respectively. The collector returns P. The literal I inhabits the supplied P input. For the source, assign one simple atom to both branches and instantiate u as an ordinary endomorphism on the homogeneous selector type. This makes F I positive by the ordinary rules.

**Result.** This client accepts the identity with the two rigid branch types still distinct. It cannot separate. A stronger client would have to force a single polymorphic selector declaration to serve both uses in every typing of F I. [Lean checks](../../../formal/Problem5/Work/Q022Constraint.lean) · [Shared-witness theorem](../Q021/attempt.md)

Run `(cd formal && lake build Problem5.Work.Q022Constraint)`. The all-kinds negative verdict applies to the prescribed input type from Q021, while the two-selector client tested here has an explicit positive Fω derivation.
