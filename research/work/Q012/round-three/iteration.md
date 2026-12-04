# One polymorphic iterator for pushes, peels and their compositions

**Proved fragment.** Every finite application tree of Church numerals has one
Fω scheme at which a shared term variable can iterate steps going in either
direction. The same declaration supports distinct specializations. It also
supports arbitrarily nested higher-order clients in the typed fragment below.
This extends the [positive-direction calculation](../../Q010/indexed-iteration.md)
and the [two-call peeling control](../../../claims/C007.md).

## Two independent transitions in a consumer

Fix finite kinds k,l, C:k→l→*, H:k→k and J:l→l. Define

```text
D(C,H,J) = ∀i:k.∀j:l. C(H i,j) → C(i,J j).
```

Here C(i,j) abbreviates curried constructor application. A Church numeral n
has type D(C,H,J)→D(C,Hⁿ,Jⁿ). With n=0 both transitions are identity
constructors. Under s:D(C,H,J), start its argument at C(Hⁿ i,j). At the
m-th call, counting from zero, instantiate s at Hⁿ⁻¹⁻ᵐ i and Jᵐ j. The two
adjacent call types match and the final result is C(i,Jⁿ j). Generalize i,j
under the s assumption, then discharge s. Since the numeral is closed, also
generalize C,H,J. Lean checks that one fully quantified type for every n
and every pair k,l in `twoIndexNumeral`. The quantification over **kinds**
is external, and the quantifiers in the Fω type are over constructors.

**Application trees.** Give a leaf n value n and an application L U of
values m,n value nᵐ, including 0⁰=1. The preceding type holds with n equal
to the value of any such tree, for its literal subject. Prove it jointly
with the wholly forward version, whose input is C(i,j) and output is
C(H i,J j). For a numeral the forward case uses the indices Hᵐ i,Jᵐ j
in ascending order. The proof is uniform in the ambient environment.

For either version, write D for its step type. At constructor kinds k→k
and l→l choose the binary family Y(F,G)=D(C,F,G) and the two forward
transitions F↦Fⁿ and G↦Gⁿ. The right hypothesis generalized over F,G types
U at the wholly forward step on Y. The left hypothesis for the wholly
forward version permits iteration of that step m times. Apply L to U and
instantiate at H,J. In every application to an index, the resulting
constructors equal H raised to nᵐ and J raised to nᵐ by β-conversion.
No type-level η rule is required. Generalizing C,H,J gives one usable scheme
again. The tree extension is an ordinary induction, building on the
constructor-level method in [C005](../../../claims/C005.md).

For a concrete shared consumer take independent proper types Q,B,O, a:Q,
p:B, m:Q→Q→B and h:(Q→Q→B)→B→O. Use the literal closed 2 as the argument
of the following lambda, with L=λr.r a and K=λr y.r:

```text
(λt. h (t K p) (t L m)) 2
```

Give t the single scheme above with n=2 and k=l=*. At its first occurrence
choose C(i,j)=j, J(x)=Q→x and H the identity. K supplies the step and the
result on p is Q→Q→B. At the second occurrence choose C(i,j)=i,
H(x)=Q→x and J the identity. L supplies the step and the result on m is B.
Vacuous prefix binders are introduced by fresh generalization and removed by
instantiation. In C007 alone, the two calls of L specialize at Q→B and B.
For 22K the application tree has value 4 and the positive projection specializes
at its evolving tail. A single t declaration suffices because the carrier
choice belongs to the call. The [obstruction](spines.md) applies if the
carrier choice is frozen for both operations.

## A typed higher-order fragment

Fix Q:*, a:Q, and let QᵈX be d copies of Q→ in front of X. A program with
input d and output e has this target scheme:

```text
P(d,e) = ∀X:*. QᵈX → QᵉX.
```

Its simple source type is R→R. P(0,1) types K and P(1,0) types L. Source
K uses one fold, and L uses one unfold. In the simple-client presentation
they can instead be written λr.c(λy.r) and λr.(u r)a with the designated
fold and unfold constants. After substituting I, the explicit identity
applications have their required types by ordinary instantiation at the
already chosen type. No beta expansion theorem for arbitrary terms is needed.

Use types built from program types (d,e), fixed ordinary result atoms, iterator
types indexed externally by v, and arbitrary arrows between these types.
Interpret an iterator type v by the single scheme above at k=l=* and value
v, and by End(R→R) in the source, where End(A)=A→A. Interpret ordinary
arrows homomorphically. Variables, ordinary lambda and application use the
usual three rules on these types. Add the following rules, with their indicated
pure subjects:

- K and L have the two program types just given. A closed Church numeral
  application tree has the iterator type of its value.
- A program with (d,e) can also have (d+t,e+t), for t≥0. At fresh X
  specialize the original scheme at QᵗX and generalize X.
- For f:(d,e) and g:(j,p), the composition λx.g(f x), with x fresh, has
  type (d+s,p+t) whenever e+s=j+t. For example choose the common depth
  max(e,j). At fresh X instantiate f at QˢX and g at QᵗX. Lean checks the
  shared-function combinator λf g x.g(f x) at all these profiles in
  `compositionTyping` for a closed choice of Q. The same proof works for
  any well-kinded Q.
- For t of iterator type v and f:(d,e), the program t f has type
  (b+v(d−b), b+v(e−b)), with b=min(d,e). If e≥d choose C(i,j)=Qᵇj,
  J(x)=Qᵉ⁻ᵇx and H the identity. If d>e choose C(i,j)=Qᵇi,
  H(x)=Qᵈ⁻ᵇx and J the identity. In each case, instantiate and generalize
  the leading type variables to align f with D. The output is the stated
  profile, including the valid (b,b) at v=0. The Lean theorem
  `reverseNumeral` directly checks the decreasing case (1,0) for all numerals.
- If a value at a chosen seed type Qᵈ⁺ᵗB is supplied to f:(d,e), its
  application has type Qᵉ⁺ᵗB. This follows by instantiation at QᵗB.

**Soundness.** Induct on these derivations. A term variable retains its
interpreted type in every premise, including higher-order variables passed
or returned as values. Lambda and application discharge or consume precisely
the interpreted arrow. The five rules above give target derivations of the
stated raw terms. Thus all such clients, at unbounded simple arrow order,
have Fω typings. When a seed is used, give that seed source type R and the
corresponding target type. The theorem requires the specified context
assignments for open programs.

This fragment gives explicit sufficient profiles. It does not infer them for
every simple client of the two raw casts. In particular, an unknown function
that accepts a program and returns another program may tie their input and
output indices in a way the rules do not express. The global client test
and TLCA Problem 5 remain open.
