# Checking the two judgments with names

The classification uses [Positive](../../../formal/Problem5/Positive.lean)
and [Omega](../../../formal/Problem5/Omega.lean), the judgments of
the exact minimum. This check changes how binders are written.
The subject of a judgment is always the same pure term up to
renaming bound variables. Index 0 denotes the nearest binder.
The two type systems have independent environments.

## Curry-style Fω

For any closed M, the following are equivalent.

1. M has an Omega typing.
2. Some named term S has code M under **every** surrounding term
   name list, and has a [named Curry assignment](../../../formal/Problem5/Work/Q006NormalAssignment.lean)
   in some finite well-formed environment.

The second item includes precisely a choice of named representative
of the closed α-class. If S had a free variable, one could put its
name arbitrarily far back in the surrounding list and change that
occurrence's index. For closed S all occurrences resolve before
reaching this list.

The direction from 2 to 1 is [C140](../../claims/C140.md). For 1 to 2
the [new proof](../../../formal/Problem5/Work/Q120Names.lean) chooses
natural numbers for names, separately for terms and constructors.
For a context of length d use i ↦ min(i,d), with d+1 fresh. The map
distinguishes all declared indices. Its total extension also interprets
raw intermediate constructors in a conversion. Push the current fresh
name at index 0 under a binder and increase the fresh name by one.

For constructor renaming, pair the two stacks of bound names. If each
old variable is paired with its renamed occurrence, so are the two
constructor spellings by induction. Under either binder the new
indices 0 correspond and the earlier names are strictly below the
two new names. This proves both the freedom to change fresh names
and the α-equivalence needed when lifting the constructor context.

For substitution work with a common fresh name under each binder.
Suppose every indexed variable translates to an instance of the
named substitution. The arrow and application clauses compose these
instances. At either binder its name is above the replaced name
and does not occur free in the argument. Index 0 is left alone.
Every earlier image is shifted by one, which only changes bound names
by the renaming result. Thus the named replacement is capture-free.
This proves the β clause of constructor conversion and the universal
instantiation clause of term assignment. Neither clause performs a
β-step on a subject.

Now translate a typing derivation by induction. Lookup is nearest
among distinct active names. Generalization uses the fresh name for
the eigenvariable. Its freshness for every term declaration follows
from the bound on free constructor names. The shifted context in
the premise returns to the original context by pointwise α-renaming.
A separate induction translates each kinding rule, including rules
for arbitrary arrow kinds. Reading the named subject back gives M in every ambient
name list because M was closed. This establishes
`Q120Names.correspondence` for closed typability. The result makes no
fixed-context or open-subject claim.

## Positive recursive types

Use the named type syntax, variance and validity of
[Q007](../../../formal/Problem5/Work/Q007.lean). As there, term
binders use indices. For arbitrary μ expressions write the
[capture-free rule explicitly](../../../formal/Problem5/Work/Q120NamesSource.lean).
The two conversion rules relate μX.A and A[X := μX.A] on the same
term. They do not give a rule for changing a proper part of an arrow.

A replacement derivation descends through an arrow and, when the
binder is distinct from X and fresh for the argument, through a μ.
A subtree with X absent is unchanged, including when X is shadowed.
A conflicting binder can be renamed to a fresh name first. These
clauses implement the usual capture-avoiding operation. In the test
μY.X with X := Y, Lean checks μZ.Y and rules out μY.Y.

To translate to indices start with the identity on free type names.
Binding X maps X to 0 and increases all other images by one. This
preserves injectivity. In the polarity calculation a shadowed old
name has no image in that subtree. In all other cases induction
respects the change of sign on the left of an arrow and the unchanged
sign on its right. Hence the two validity tests agree, also for
vacuous binders. Paired stacks of binder names prove that α-equivalent
types have equal codes.

For substitution let the two name maps be ρ before and τ after
replacement. Require the indexed substitution to send ρ(X) to
the code under τ of the replacement, and each ρ(Y) for Y ≠ X
to the variable τ(Y). Induction on the replacement proves equality
of the two results. At a fresh μ, lifting the replacement agrees
with changing its name map because the new binder is absent from
its free names. Specialize to the map binding X before unfolding,
and the original map afterwards. This gives exactly
`Positive.unfoldBody`. All assignment rules now translate, including
α-renaming in a context. This proves `Q120NamesSource.indexed`.

That direction is sufficient to exclude all other named source cases.
For W and V the reverse direction is direct. Both have named type
H→H where H = R→o and R = μX.o→X. Both substitutions are into o→X,
which contains no binder. The [separate named spellings](../../../formal/Problem5/Work/Q120Named.lean)
also check the positive rules of Q007 directly for these two terms
and exclude all named target assignments to the displayed spellings.

Finally `Q120NamesSource.transfer` combines exactly these directions
with the classification. A purported named separator gives an indexed
one since any indexed target typing would yield a named assignment.
Each indexed winner has the direct named positive derivation and any
named target typing would give an indexed target typing. No general
equivalence with unrestricted textual substitution or with extensions
of the published rules is assumed.
