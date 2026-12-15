# Q120 · Two applications starting at identity

[Claim on #124](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/124#issuecomment-7718560550)
· [Problem and quantifiers](../../../problem.md)
· [Statement in Lean](Result.lean) · [Checks and review](checks.md)

Write I = λv.v and M(U) = (λx.x (x I)) U. The abstraction on the
left costs seven nodes. Each variable occurrence, application and
abstraction costs one, so |M(U)| = 8 + |U|. For closed U of size 11
**no such U separates**. Lean proves

    Positive.Typable (M U) → Omega.Typable (M U)

The comparison keeps the same raw term up to α. No reduction, expansion
or insertion of a coercion is allowed. The target permits any finite
kind order, term context and result type.

Together with the [two minimum terms](../../../claims/C186.md) and
[C182](../../../claims/C182.md), this makes 20 the least total size
for this fixed client with a closed argument. C186 excludes all
sizes through 17. One 18-node representative begins with a lambda.
The other has two lambdas at the start of its operator. Neither
shape is M(U). The new theorem covers 19, and C182 attains 20. This last
deduction combines established results on paper. The new Lean
theorem is independent of C186 and concerns size 19 only.

## Method and evidence

The plan was to list the arguments independently, check the original
applications against the existing filters, then prove every remaining
case individually or verify a witness. The first search left 38 unknowns.
Its output alone gives no negative conclusion.

[explore.py](explore.py) generates prefix words by size and binder depth.
At size one use every in-scope index. Otherwise prefix a lambda to a
smaller body at depth one greater, or take an ordered pair of terms at
the same depth whose sizes sum to one less. The root and the size of
the left child recover the choice uniquely. The resulting **31,092**
distinct words have 2, 4, 6, 8 or 10 lambdas, with counts 938, 15,810,
13,164, 1,170 and 10 respectively. A, L and a, b, … denote application,
abstraction and indices 0, 1, … . [Compare.lean](Compare.lean) uses
Q110FiniteTyping.termsAt for a second enumeration. The runner compares
all wrapped terms in order and compares [C182](../../../claims/C182.md)
separately. Its U = λg y.g (λz.g (g (y z))) costs 12. The filters
leave it unknown. The theorem `control` checks both sides of its
established separation on this exact client.

The measured counts below describe the first applicable check. A term may
pass more than one test.

| Check | Count | Evidence required |
|---|---:|---|
| Negative cycle | 21,800 | Valid equation merges and a closed walk with an odd number of input edges |
| Strict System F | 9,103 | Term erasure and a successful derivation |
| Unary roles | 151 | A derivation using the uniform and shared input rules |
| Reserved cases | 38 | Separate Fω scripts with exact erasure |

[Scope.lean](Scope.lean) proves coverage in a different order. Take all
2,188 unary-binary shapes of size 11, including those with no closed
filling. Induction places every in-scope U among the fillings of its
shape. The generated proof checks equality of the concatenated shape
lists with Q115ShapeCover's list. For each shape the kernel computes all
fillings and consumes one [hint](../../../../formal/Problem5/Work/Q120Hints.lean)
per filling. A missing or extra hint invalidates the check.
The negative cases contradict positive typing on the whole closed
application. For the typed hints the two old 18-node exceptions are
impossible by syntax. Direct markers have a separate rule requiring
membership in the reserved list. No size-18 classification theorem or
completeness assumption on type search enters this argument.

## How the 38 typings work

[Rows.lean](Rows.lean) uses the existing
[Fω checker](../../../../formal/Problem5/Work/Q018JointObserver.lean).
Each successful script carries a derivation. Its conversion steps are
on types alone. Lean checks that erasing all 38 scripts gives exactly
the ordered list of applications to the reserved arguments. Each
script assigns a single polymorphic declaration to x. The two uses
of x may instantiate that declaration differently.

For 30 rows, a word denotes a unary type constructor. Read it from
right to left starting at X. The letter s prefixes an arrow with a
fixed domain D. The letters t and u apply two constructor parameters.
For a row with words A, B, Y give g the type ∀X.A(X) → B(X), then
generalize X and bind y at Y(X). Each call of g replaces a prefix A
by B and leaves the suffix intact. The last two words in the row
supply those suffixes at the outer and inner calls. First specialize
t to identity and u to the operation X ↦ D → X. Then A and B agree,
so I has the required type. Swap t and u at the second use. The
first output now matches the second input. Six other rows use separate
domains for z and λt.z.

The remaining two rows are

    U₂₀ = λg y.g (λz w.y (y z))
    U₂₅ = λg y.g (λz.y (y (λw.z)))

Put D = ∀A.A, S(X) = D → X, and G(T) = ∀X.X → T X. Define

    P₂₀(T) = ∀X.X → D → T(T X)
    P₂₅(T) = ∀X.X → T(T(D → X)).

Each Uᵢ has type `∀T:*→*.∀H:*.(Pᵢ(T) → H) → G(T) → H`.
The two y calls first take Z to T Z and then T Z to T(T Z),
where Z is X or D → X respectively. Set H = Pᵢ(S). First instantiate
x at S and H. The input is H → H and the output is G(S) → H.
At the second use take the identity constructor and H. In both rows
Pᵢ(identity) = G(S), so x accepts that output. This argument uses
the fact that the inner two calls are to y. C182 calls g inside its
own argument.

## Replay

From the repository root, use Lean 4.33.1 and Python 3.12.

```sh
out=$(mktemp -d)
export LEAN_NUM_THREADS=1
nice -n 16 python3 -Bu research/work/Q120/identity19/census.py "$out/run"
cat "$out/run/axioms.log"
```

This standalone replay uses the incremental Lake cache for unchanged
dependencies. Generated sources, objects and per-module kernel logs go to a new directory outside the
checkout. A final `leanchecker --fresh Problem5.Work.Result` replays the
combined proof with its imports. No benchmark input or prior
generated module is required.
