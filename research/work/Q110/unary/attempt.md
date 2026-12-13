# A unary callback rule

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7679127013).
Start at 904ad2b.

Try the higher kind from Q117 without fixing the syntax of the callback.
Bind g at ∀X. X → T X for a fresh unary constructor T. A callback body
may use variables, lambdas and applications headed by that binder.
Generalize T once. Each call of the shared function then chooses T from
the actual argument of type ∀X. X → A. If the callback body starts with
a lambda, make the result polymorphic in that same form so calls can nest.
Track which local variables admit this form, including under intervening
lambdas. An arbitrary variable of rigid type X does not qualify.

Prove soundness on raw terms, check the 56 search misses as a separate list,
and try to falsify any rule that confuses binders. Check the exact subject
syntax, kernel replay, hypotheses and axiom sets. A success here need not give
a strict System F typing or a larger numerical lower bound.

## Proof

The [general rule](../../../../formal/Problem5/Work/Q110Unary.lean)
records three possible facts about a type. A plain value has some
type. A uniform value has a type ∀X. X → A where A may mention X.
A shared value has type ∀T:*→*. (∀X. X → T X) → B with a recorded
fact about B. These facts are stable under renaming and substitution.

The body of a uniform lambda is checked at a fresh rigid X. The
new term variable has plain status. In an ordinary lambda one may
instead assign the parameter ∀X. X → X. In a shared lambda the new
variable has the uniform type ∀X. X → T X. Both latter choices permit
calls at any argument type. When a shared term is applied to a uniform
value of type ∀X. X → A, instantiate T with the constructor λX.A.
Constructor beta conversion gives the required domain, even with
captures. Its proof shifts A under the new binder and substitutes back
the bound variable. No term conversion is involved. A redex may bind
the actual synthesized type of its argument throughout the body.

For the [syntax corollary](../../../../formal/Problem5/Work/Q110UnarySurface.lean)
start with ordinary marks on the prefix. Mark g ordinary, so B can
be typed by the variable, lambda and ordinary call rules. This makes
λg.B shared. In C mark f as the callback. Its arguments are either
ordinary variables or lambdas whose first binder receives the rigid
mark. Other lambda binders remain ordinary. The hypotheses ensure
that a rigid variable can be used as a leaf without asking for a
uniform type. Translate the marks back to typing rules by induction,
bind the shared callback and close the prefix. The grammar permits
repeated calls and has no size bound.

In the witness the payload a (f I) passes these checks, including
the rigid identity binder in I. The callback body λy.g (λz.g (g y))
passes too. Allowing the single extra call r (a (f I)) suffices to
admit this separator. This is a boundary for the stated grammar.
No necessity of that particular call for arbitrary separation follows.

## Finite test

The search in [derive.py](derive.py) builds explicit trees. The Lean
proof checks each tree against its original subject. The 56 compact
JSON lines have SHA-256
`b3af5061e77d3ed27c2d6a60056f8b839a712f18785dfa35febf5b359ce83de3`.
To check selection, start with the [scan](../seventeen/attempt.md)
and use its `work` directory. For a fresh kernel replay run the
following in a clean checkout with Lean 4.33.1 and Python 3.12.

```sh
dir=research/work/Q110/unary
sed -E 's/^[0-9]+ //;s/ //g' "$work/misses" | cmp - "$dir/subjects.jsonl"
python3.12 -B "$dir/derive.py" "$work/generated.lean"
cmp "$work/generated.lean" formal/Problem5/Work/Q110UnaryTable.lean
cd formal
export LEAN_NUM_THREADS=1
lake build Problem5.Work.Q110UnaryTable Problem5.Work.Q110UnarySharp Problem5.Work.Q110UnaryNecessary
for m in Q110Unary Q110UnarySurface Q110Identity Q110UnarySharp Q110UnaryPositive Q110UnaryNecessary Q110UnaryTable; do
  lake env leanchecker "Problem5.Work.$m" || exit 1
done
lake env lean ../research/work/Q110/unary/Controls.lean
lake env lean --stdin <<'LEAN'
import Problem5.Work.Q110UnarySharp
import Problem5.Work.Q110UnaryNecessary
import Problem5.Work.Q110UnaryTable
open Problem5.Work
example : Q110UnaryTable.subjects.length = 56 := by rfl
#print axioms Q110Unary.sound
#print axioms Q110UnarySurface.typable
#print axioms Q110UnarySharp.oneException
#print axioms Q110UnaryPositive.typable
#print axioms Q110UnaryNecessary.necessary
#print axioms Q110UnaryTable.allTyped
LEAN
```

## Positive refinement

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7679299788).
Keep one semantic input D for f under all binders. For the input r of
each supplied lambda, the source equations must give D = R → S with
r of type R. Passing r directly to f would give R = D. Passing f to
itself also forces D = D → S. Test whether this suffices to remove
both variable restrictions for positively typed terms.

The [refinement](../../../../formal/Problem5/Work/Q110UnaryPositive.lean)
proves this. Invert the semantic equations after removing the prefix.
The supplied argument is a lambda, so f has an arrow value. Track its
input D at every depth. Ordinary variables need no invariant. The two
forbidden direct passes would each force D = D → S. Evaluating both
sides on the infinite all-input path would equate a proposition with
its negation. Thus every direct variable argument to f is ordinary.
The earlier target theorem applies without changing the term.

The first version needed an informal induction from the syntax to the
two grammars. The [explicit necessity theorem](../../../../formal/Problem5/Work/Q110UnaryNecessary.lean)
now takes just closure, separation, variable heads in both bodies and
the restriction on arguments of f. It traverses the client, keeping
the index of f and the marks on supplied binders separate. If the
traversal finds no marked operator, it constructs a client derivation
and so contradicts separation. The [controls](Controls.lean) instantiate
both syntax premises on C144, check the marked call, distinguish a
shadowing ordinary variable from a marked binder and reject a computed
input.

## Verification

The clean source archive of 631d97e regenerated the exact table,
built all six modules and replayed them with leanchecker, including
a separate replay of the existing Q110Identity. All controls passed.
The six axiom sets matched formal/audit.json. The general rule, the
surface theorem and the finite target list use propext and Quot.sound.
The positive refinement, explicit necessity and 24-node boundary also
use Classical.choice. [Independent review](../../../../reviews/q110-unary.md).
The next question is how far the argument extends when f can take a
computed input.
