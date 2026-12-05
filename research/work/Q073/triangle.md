# Two successive calls to each step binder force three producer links

**Proved in Lean.** Let `T(m) = λf.λx.f (f m)`. Every producer-deterministic annotation of `T(m) T(n)` contains three labels A, B and C with links A→B, B→C and A→C. The raw tails can differ and can refer to the two binders or the ambient context. In particular this covers every literal Church numeral pair with both indices at least two. Inverting the final application gives the requested theorem for `(2 2) K`. The prefix `2 2` itself is ordinarily simply typable. [Proof and typing control](../../../formal/Problem5/Work/Q073Triangle.lean) · [Issue #75](https://github.com/mhenglein/positive-recursive-types/issues/75)

## Exact statement

In de Bruijn syntax the two explicit occurrences of f have index 1. Insert each tail as given under those binders, without shifting it. For every pair of raw terms m,n, every label type V admitted by Q071, every ternary edge relation e, every pair of predicates prod and use, every label context g and every result label v, assume:

1. At a produced head, any two edges agree on both input and output (`FunctionalOn e prod`).
2. `Annotations e prod use g (T(m) T(n)) v` holds.

Write S for `Need e prod use`. It selects used heads and closes under outputs of selected producers. A conflict is a selected producer with an edge whose input is selected. A link r→q requires conflicts at both ends and a path from r's **input** to q. Each step follows the output of a selected producer. The empty path is allowed. The conclusion uses this exact `Link e prod S` for all three pairs. It has no finiteness, distinctness, positivity or source-typing premise. [Definitions](../../../formal/Problem5/Work/Q071ProducerEdges.lean) · [Literal subject](../../../formal/Problem5/Syntax.lean) · [Q010 control](../../../formal/Problem5/Work/Q010.lean)

## Proof

Write e(H,I,O) for an edge with head H, input I and output O. Invert the two lambdas and two applications in each operand. The common variable index 1 gives the same step label at both calls. Use the label of each tail from the application premise. Its origin and its relation to the inner binder are irrelevant.

1. Let A label the left operand and B the right operand. The application selects A. Its edge at A agrees with the left lambda's edge by determinacy. Hence the left operand's step binder is B. Its calls select B and give e(B,x,y) and e(B,y,z).
2. The right operand produces B and has edge e(B,C,D), where C is its step binder and D its inner lambda. Its two calls select C. Determinacy at B equates D with y by the first call's output, and C with y by the second call's input. Thus D=C. In particular C is produced and e(B,C,C) holds.
3. The right operand's calls give e(C,p,q) and e(C,q,r). Determinacy at C gives p=q, hence e(C,p,p). Since C is a selected producer, output closure selects p. Thus A conflicts at input B, B at input C, and C at input p.
4. The links A→B and B→C each use an empty path. For A→C start at B, the input of A. Follow e(B,C,C) once to C. This uses a selected producer. These are explicit witnesses even if some labels coincide.

For any k≥2, Q010's `numeral k` is literally `T(f^(k−2) x)`. Rewrite k as (k−2)+2 and unfold the iterator twice. Applying the general proof at i and j yields `numeralPairTriangle`. For two, the tail is variable 0 and both specializations are definitionally equal to the repository's literal terms.

The last application in `(2 2) K` contains exactly this annotated prefix. No inversion of K or assumption on its label is needed. In Q062 numbering for the complete control, (A,B,C) is (2,0,4). Q071's computation gives the same three pairs at distances 0, 0 and 1. The proof above quantifies over all annotations. [Q062 computation](../Q062/dependencies.md) · [Q071 comparison](../Q071/graphs.md)

## Boundary checks and handoff

For any simple type T, let E(T)=T→T. Each numeral types at E(E(T)). Instantiate the left numeral at E(T) and the right numeral at T. Application types the literal prefix at E(E(T)) in any simple context. The checked declaration is `twoTwoSimple`. Thus a triangle can occur even in ordinary simple typing. For the label-distinctness boundary, give every site the same label and take e, prod and use everywhere true. This satisfies determinacy on a one-element label type, and all three link witnesses coincide.

Under the extra Q071 premise `Realized e vals`, `noSelfLink` separately excludes A=B, B=C and A=C. To transfer this obstruction to a reduct containing any `T(m) T(n)`, invert that reduct's annotation down to the occurrence in its local context. The remaining ancestor step uses preservation of the same relations under reduction, which is the separate reduction work on #75. The general two-conflict typing question remains open.

The branch starts at `7d4872dccfdea1938618ed442ebd3ac50798fc67`. From `formal/`, run `lake build Problem5.Work.Q073Triangle` and `lake env leanchecker Problem5.Work.Q073Triangle`. With Lean 4.33.1, axiom readback for `doubleCallTriangle`, `numeralPairTriangle`, `twoTwoTriangle`, `twoTwoKTriangle` and `twoTwoSimple` lists only `propext`. Definitional equality also checks `Term.twoTwoK = (Q010.numeral 2) (Q010.numeral 2) K` with the displayed applications left-associated.

Two additional Lean checks apply the general statements to unequal tails (left tail variable 2 from the ambient context, right tail `f x`) and to the literal pair of numerals 2 and 7. Both are instances of the unbounded theorems.
