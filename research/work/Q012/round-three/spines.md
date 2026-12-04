# Why a uniform forward index cannot support both stream operations

**Ordinary impossibility theorem.** Fix any well-formed Fω environment,
including a free variable a. Let K=λr y.r and L=λr.r a. There are no finite
kind k, family C:k→*, and transitions J,H:k→k in that environment such that

```text
K : ∀i:k. C i → C(J i)
L : ∀i:k. C i → C(H i).
```

The result allows different transitions and arbitrarily high kinds. It also
has the stronger split-index form below. The full TLCA inclusion remains open.

## Two elementary bounds

For a normal proper type A, follow its right spine. At ∀ open the binder with
a fresh rigid parameter. At an arrow follow the codomain. Eventually one
reaches a neutral head, possibly applied to constructors. Write l(A) for the
number of arrows crossed. Use the unique constructor β-normal form before
taking this spine. Fix fresh names to distinguish outer free parameters from
opened binders. [BLRU97, §2](../../../../sources/originals/BLRU97.pdf) · [Constructor confluence](../../../../sources/originals/KOZEN10.pdf)

1. If a term begins with n lambdas and has type A, then n ≤ l(A). Instantiate
   actual leading universals with fresh parameters and invert the first
   lambda at its arrow. Continue in the codomain. A lambda cannot have a
   neutral core below its leading universals, by generation. The bound is
   independent of the term context.
2. If the spine of A ends at a **free rigid** constructor variable v, a term
   variable x:A cannot take more than l(A) term arguments in any typing
   that retains its declaration. For detail, a typing of x applied to m
   arguments has normal result with the same terminal head v and l(A)−m
   remaining arrows, and requires m ≤ l(A). Induct on that typing, allowing
   fresh constructor parameters. Lookup starts at A. Fresh generalization
   adds no arrow and cannot bind v from the declaration. Instantiating
   an outer universal preserves the spine: substitution cannot alter its
   displayed arrow and universal nodes or its free terminal head. It can
   change the domains and arguments of the neutral head. Conversion preserves
   the spine. In application use induction on the function premise and
   consume its first arrow. A lambda introduction has the wrong subject.

The rigidity condition in the second bound matters. At ∀X.Q→X, a variable
can provide arbitrarily many arguments by choosing X to be a long arrow
type. Its terminal parameter is bound by that universal.

## Proof for a forward family

Take fresh rigid i:k and normalize C i. If its terminal head is not i,
replacing i by any well-kinded constructor leaves the right-spine length
unchanged. Substitution can change domains or arguments but cannot replace
the terminal head, including an eigenvariable introduced along the spine.

Repeat the proposed push at i,J i,…, starting with fresh x:C i. Subject
reduction gives a term with n leading lambdas at C(Jⁿ i). Choose n larger
than l(C i). Bound 1 forces the terminal head of C i to be i. Now repeat the
proposed peel at i,H i,…, starting with x:C i. The term reduces to x followed
by n copies of a. Bound 2 forbids it for the same n. All fresh variables
and assumptions may be chosen in one extension of the original environment.
[Subject reduction, BLRU97 theorem 2.18](../../../../sources/originals/BLRU97.pdf)

This refutes a generic extension of C003's arrow translation. Suppose the
stream index family is arbitrary C and the q family is D. At a source arrow
use ∀j.E(input,j)→E(output,f j). A uniform fold implementation on a tag
function t has domain ∀j.D j→C(t j) and returns C(F t).
Under x:C i, the literal λy.x supplies the constant t=λj.i. Applying the
identity cast and reducing gives K at the forward step with J i=F(λj.i).
A uniform unfold on i gives ∀j.D j→C(U i j). Choose a fresh tag s and a:D s.
Applying it and reducing gives L at the forward step with H i=U i s.
The theorem contradicts the two requirements. The argument also works for
closed cast helpers that beta-reduce to I.

## Independent input and output indices

More generally take finite tuples u of input indices and v of output indices
at any finite kinds. Let C(u,v) be any proper-type family. Each of K and L
may choose its own tuple transitions T on u and S on v. Even then they
cannot *both* have a step of the following form for the **same C**:

```text
∀u v. C(T u,v) → C(u,S v).
```

For either operation, n uses take an input at C(Tⁿu,v) to C(u,Sⁿv).
To see the matching, at call j, starting at j=0, plug Tⁿ⁻¹⁻ʲu and Sʲv
into the step. This calculation requires no inverse of either transition.

Apply it first to K. For arbitrary n the output accepts n leading lambdas,
even though the input variable's type depends on n. Bound 1 implies that
the terminal head of generic C(u,v) must be one of v. Otherwise substitutions
on v preserve the spine length. If v is empty, push alone already fails.
Now apply the calculation to L using its own transitions. For every n a
variable at C(Tⁿu,v) must accept n copies of a. Substitution on u preserves
the finite spine and its rigid terminal head in v. Bound 2 gives the
contradiction. The case u empty recovers the forward theorem. In particular
K alone cannot be a uniformly backward step ∀i.C(H i)→C i.

**Limits.** This result rules out a fixed carrier C with the displayed
independence and universal quantifiers. It does not require C to have a bounded
rank chosen in advance. It leaves open client-specific specialization, linked
input/output indices, and schemes outside this form. Push and peel can share
individual arrow types. For example, in a:Q both have type ⊥→(Q→B) where
⊥=∀X.X. A *consumer* quantified over C can also handle both directions by
choosing a different C at each call. [Positive construction](iteration.md)
