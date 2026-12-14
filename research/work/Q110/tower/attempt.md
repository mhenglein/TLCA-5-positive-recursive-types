# A second kind of iteration

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7684515052).
Base 489b9bc. Try to type λa₁…aₖ.(λx.xⁿ aᵢ) (λg y.B) for arbitrary n.
The superscript abbreviates n nested calls. There is only one copy of
the callback. The interesting case of the six-node operator is n = 2.

Take G(T) = ∀X.X → T X and H(R) = ∀T.G(T) → R T. Give g type H(R)
for fresh R, and type λy.B at ∀T.G(T) → A using the C174 synthesis.
Generalizing R gives a single declaration for x. Each call consumes
an H value and produces a new H value. Start with a prefix parameter at
bottom and abstract the actual output at each call. Check open captures,
substitution under both type binders, and positive source restrictions
if the syntax check permits passing a marked binder to g. Look for a
failure at a computed argument or a call to a marked binder.

Two further choices give complementary restrictions. If y never occurs
as a function, give g type G(T) and y a rigid type. The result of the
callback is another G value. If g receives only variables other than
itself and calls headed by variables other than itself, bind every
variable except g at bottom. Give g an arbitrary arrow and generalize
its domain and codomain. The callback returns another arrow so it
iterates again. Check that the direct g g case is already impossible
by the source semantics. Test all three sufficient conditions on the
existing C175 lists, separately from the general proofs.
