# When the mixed vertices of a term graph are acyclic

**Proved target criterion.** Let M be an open or closed pure lambda term.
Build its finite graph of arrow constraints with shared vertices for equal
types. Mark each vertex reached by an actual lambda result, and each vertex
reached by the function operand of an actual application. If the vertices
with both marks induce an acyclic directed subgraph, the literal M has a
Curry Fω typing. A source derivation is unnecessary. Thus the graph of any
TLCA separator must contain a cycle made entirely of doubly marked vertices.
Whether any such term separates remains **UNKNOWN**.

[Lean proof](../../../../formal/Problem5/Work/Q012RoleGraph.lean) · [Coordinator's criterion and independent review](https://github.com/mhenglein/positive-recursive-types/issues/2#issuecomment-7425715175) · [Executable and source investigation, #5](https://github.com/mhenglein/positive-recursive-types/issues/5)

## From graph vertices to term annotations

For a lambda with vertex v, its parameter and body have vertices dom(v)
and cod(v). For an application whose function has vertex v, the argument
and application result have these same two vertices. All occurrences of
a binder use its declared vertex. Quotienting the arrow constraints must
identify the respective domains and codomains whenever it identifies two
arrow vertices. Include both directed edges v→dom(v) and v→cod(v).
A vertex with no arrow constraint can receive arbitrary children because
the local rules never inspect them there.

Classify v as **neverLam** if it has no lambda producer, **store** if it
has a lambda producer and no function use, and **mixed** if it has both.
In the mixed induced graph, give v the maximum number of edges on a path
starting at v. Finiteness and acyclicity make this a natural number.
It strictly decreases on each mixed-to-mixed edge. This ordinary finite
graph argument supplies the input to Lean's `RankedGraph.ofMixedRank`.
That definition gives both terminal roles height zero and each mixed vertex
height one plus its rank. Recursing on height defines a finite shape:

```text
shape(neverLam) = neverLam
shape(store)    = store
shape(mixed v)  = arr(shape(dom(v)), shape(cod(v)))
```

`Realizes` records the local graph facts above on the given term. By induction,
lookup takes the declared shape. A lambda uses either the store or the indexed
lambda rule. An application uses either the bottom or the indexed application
rule according to its function vertex. Both children use one context. This is
`annotate`. Together with the next theorem it gives `graphTypable`.
The module takes the incidence witness and mixed ranking as inputs.
Its theorem applies to any graph with those witnesses, including the
principal quotient. Verification of a concrete enumerator's output against
those inputs belongs to #5.

## Literal target derivation

For a finite shape s, write k(s) for its tag kind and E(s,i) for the proper
type represented by a tag i of that kind. Here ⊥ means ∀X:*.X.

| Shape s | k(s) | E(s,i), up to constructor β |
| --- | --- | --- |
| neverLam | * | ⊥ |
| store | * | i |
| arr(a,b) | k(a)→k(b) | ∀j:k(a). E(a,j)→E(b,i j) |

**Shared-input theorem.** For every annotation Γ ⊢ M:s, kind context Δ,
and assignment of a well-kinded input tag to each declaration x:a of Γ,
let the target term context assign x its corresponding E(a,i). Then there
exists j of kind k(s) such that the target derives M:E(s,j) in those
contexts. `translate` proves this statement without term reduction,
subject expansion, positivity, or an external metatheorem.

- A variable uses its declaration and the associated tag.
- At either lambda, weaken the old tags under a fresh i:k(a). The induction
  hypothesis for the body under x:E(a,i) gives j:k(b), which may mention i.
  Abstract x and then generalize i. The resulting proper type is
  T=∀i:k(a).E(a,i)→E(b,j). At a store lambda use T itself as the tag. At
  an indexed lambda use λi.j. Constructor β-conversion identifies its
  displayed type with T.
- At an indexed application, obtain tags f and i for its two premises
  under the same term declarations. Open the function's universal type,
  instantiate at i, and apply. The result tag is f i.
- At a bottom application, the function has type ⊥ by conversion. Choose a
  closed constructor t of kind k(b) for the requested result shape b.
  Instantiate the function at E(a,i)→E(b,t) and apply the argument. One can
  take ⊥ as the closed proper constructor and constant functions at arrow
  kinds. This step asks only for a constructor of that kind.

`annotatedTypable` chooses those same closed tags for the free declarations,
obtaining a well-formed term context in the empty kind context. The local
constructor-renaming and substitution proofs follow the indexed arrow
calculation used for fold-only typings. [Earlier translation](../../../../formal/Problem5/Work/Q012.lean)

## Boundary check

The closed control is (λf.f) (λx.x x). The outer function vertex is mixed.
Its domain and codomain are the vertex of λx.x x, which has role store.
The vertex of x has a self-loop through its domain and has no lambda
producer. The right child's application uses bottom, while the outer
application uses the indexed rule. `cyclicControl` checks this explicit
graph and the Fω conclusion, exercising all five annotation rules.

This pass uses no finite term search. A mixed-only cycle defeats this
ranking argument. It leaves the actual target typability of that term open
unless a further argument settles it. For #14 and #5 a candidate must both
survive this test and meet its separate positive-source requirements.

## Replay

From `formal/`, run `lake env lean Problem5/Work/Q012RoleGraph.lean`,
`lake build +Problem5.Work.Q012RoleGraph`, then
`lake env leanchecker Problem5.Work.Q012RoleGraph`. All three passed.
Axiom readback reports only `propext` for `translate` and
`RankedGraph.ofMixedRank`, and none for `RankedGraph.shape`. The four
other public theorems report `propext` and `Quot.sound`.
