# Combining an indexed fold with an unfold

**Ordinary proof, Q012.** The two premises at the marked application are
unfold-only before the fold is added. Translating them independently can give
the function `F:S→B` and the argument `U:q→S`, where
`S=∀X:*.q→X`. A change in the function's domain must also work at every
lookup of the same bound variable and at applications above the fold.

## A finite, sufficient certificate

Fix any finite source derivation and a natural number d. Attach a representation
(called a layout here) to each type occurrence at each rule interface. Copies
of the same declaration agree throughout their scope. Distinct declarations
of the same source type may have different layouts. Fresh names prevent capture.

| Layout for A | Tag kind | Target type at tag i |
|---|---|---|
| Plain(A) | * | The Q002 type T(A), independent of i |
| Box(A) | * | i |
| Arrow(L,N) for A=B→C | k(L)→k(N) | `∀j:k(L). E(L,j) → E(N,i j)`, using layouts L of B and N of C |
| Expose(L) for A=μp.B | k(L) | E(L,i), where L is a layout for B[p:=A] |

Permit at most d Expose nodes on any branch of a layout. T preserves variables
and arrows and replaces μ by ∀ at kind *. Declare its free atoms once at kind *.
Pick any closed proper type as the dummy tag for Plain. At an arrow the Arrow
option descends into smaller source types. Expose lowers the remaining depth
allowance by one. These facts give finitely many choices for each occurrence
at fixed d, even for noncontractive or nested μ. The check uses the following
local rules.

- **Lookup.** Use the stored layout and the same tag as the context entry.
- **Arrow rules.** For Arrow, use the abstraction and application steps in the
  indexed proof. For Plain(B→C), require Plain(B) and Plain(C) in the two
  corresponding positions and use ordinary arrows. A Box has no arrow rule.
- **Fold.** A Box output may store the entire premise type as its tag. An Expose
  output may carry the exact layout and tag of the premise. Both keep the term.
- **Unfold.** An Expose input returns its stored layout and tag. A Plain input
  returns the Plain unfolding by the Q002 self-instantiation. A Box has no
  unfold rule.
- **Optional loss of information.** At any rule conclusion one may replace a
  layout on A by Box(A), using the previous target type as its tag. One such
  step per edge suffices for these rules. There is no inverse step.

**Soundness.** Induct on the decorated source derivation with one target
declaration per source variable. The statement quantifies over all well-kinded
tags for those declarations. The arrow rules follow from the indexed proof for
any families E, including families that ignore their tags. In the Plain lambda
case choose the dummy tag for the new assumption. In the Plain application
case both translated premises have the same literal domain T(B). Fold either
uses the whole premise type as a tag or preserves it under Expose. Plain
unfold uses capture-avoiding substitution for T. Expose unfold and optional
loss preserve the target type by its definition. No term rewriting occurs.
Thus any accepted certificate gives an Fω typing of the identical subject.
[Indexed induction](indexed-folds.md) · [Q002 substitution proof](../Q002/unfold-only.md)

**Coverage at d=0.** All fold-only proofs use Box for atoms and μ types and
Arrow for arrows. All unfold-only proofs use Plain. For a mixed derivation
whose only folds are at R, mark R as indexed, propagate this choice upwards
through arrows, and leave every other atom or μ plain. This works whenever
every unfold has a plain input and a plain output under this marking. It permits
arbitrary unrelated recursive types, and μ types that hide R if their unfolds
never expose R through arrows. The per-occurrence rules can also split two
flows of the same R.

For example, take `λx f a h. h (f (λy.x)) (x a)`. Give x:R, a:q, f:R→B and
h:B→R→Z. Fold `λy.x:q→R` at the argument of f. Unfold the same x in `x a`.
Use Plain(R) for x, so both uses start at S. The lambda has type q→S. Pack
that type as the tag of Box(R) at the fold. Give f the Arrow layout from
Box(R) to Plain(B). It specializes at the tag q→S for this application.
Give h its Plain layout. Both applications above the fold type-check at B
and Z as originally prescribed by T. The outer abstraction of f may use
Arrow to discharge this one shared indexed declaration. Other prefix
abstractions can likewise use Arrow with a dummy tag for each Plain domain.
The source allows arbitrary valid B and Z. Even if they contain R, this
particular derivation uses them only at their Plain types.

## An exact failure and a repair

Use the literal term `(λr.r a) (λy.x)`, with open source context
`x:R, a:q`. Give r:R, unfold it and apply it to a to obtain R. In the
argument, give y:q, derive `λy.x:q→R` and fold it to R. There is one eligible
fold and one unfold. With d=0 the fold can return only Box(R). The domain
of the consuming abstraction must then be Box(R). Its lookup of r cannot
supply the Plain(R) required by the unfold. A Plain arrow at the application
instead requires Plain(R) from the folded argument, which also fails. Optional
loss only goes to Box. This rules out every depth-zero labeling of **this
derivation**.

Depth one suffices. Give the lambda argument Plain(q→R), use
Expose(Plain(q→R)) at the fold, and give r that same layout. Its unfold yields
Plain(q→R), which accepts the original a. No changed term is needed. The
subject even has a simple typing, with free x:b and a:q, using r:q→b.

There is another repair independent of layout search. If the folded subject
is an ambient variable x:q→R looked up directly, change its declaration to
x:R. Read it directly at the folded uses and unfold once at every old use
at q→R. All other variable, lambda, application and unfold steps rebuild.
This works for any selected set of ambient variables and any number of these
folds. A leading abstraction may discharge a changed declaration at the end.
An abstraction whose type is consumed later needs a separate check at its
supplier. Lean proves `repairVariables` and `variableFoldsTypable`. The closed
control `λx f h.h (f x) x` checks a shared variable at both types and an
application above the fold, with arbitrary valid intermediate and result types.

**Limits.** This is a proof of soundness and of finiteness for each d. There
was no enumeration of terms or layouts. The depth-zero rejection above is a
rule inversion, and the depth-one witness is explicit. Termination of a search
over all d, completeness for Q012, and completeness for Fω are **UNKNOWN**.
The general certificate proof is ordinary. The fold-only and ambient-variable
subclasses have independent Lean witnesses in the Q012 module.
