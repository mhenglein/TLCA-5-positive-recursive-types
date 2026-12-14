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

A fourth case uses E = ⊥ → ⊥. Give g type E and all other variables
type ⊥. If B begins with an application and g has no lambda argument,
all calls can return ⊥. Thus the shared lambda has type E → E.
A variable B cannot call y, and the fourth case requires that call.

## Statement for review

In λa₁…aₖ.(λx.xⁿ aᵢ) (λg y.B), assume every application in B has
a variable as immediate function. Separation requires all four.

1. B uses y as a function.
2. B contains g (g V) or g (λr.V).
3. B begins with a lambda or contains g (λr.V).
4. If no argument to g is an application, some g (λr.V) has a call
   r W in V.

In particular if B does not start with a lambda, at least one lambda
must be supplied to g. There is no claim of sufficiency. These are
conditions on raw syntax at arbitrary size. In the C175 lists all
398 target and 187 excluded terms with this unary callback and the
six-node operator fail at least one condition, in the order 1,4,2,3.
The counts only measure how often a necessary condition fails.

## Verification

The source at c21bf59 passed a clean Lean 4.33.1 build of 45 jobs,
both kernel replays and all [controls](Controls.lean). The checks
include captures, nested calls, shadowing, a computed argument and a
call to a marked parameter. The silent case uses propext and Quot.sound.
The six other audited statements also use Classical.choice.

```sh
python3.12 -B research/work/Q110/tower/measure.py "$scan/size17.jsonl"
cd formal
export LEAN_NUM_THREADS=1
lake build Problem5.Work.Q110TowerFlat
lake env leanchecker Problem5.Work.Q110Tower
lake env leanchecker Problem5.Work.Q110TowerFlat
lake env lean -DwarningAsError=true ../research/work/Q110/tower/Controls.lean
lake env lean --stdin <<'LEAN'
import Problem5.Work.Q110TowerFlat
open Problem5.Work
#print axioms Q110Tower.iterate
#print axioms Q110Tower.safeIteration
#print axioms Q110Tower.necessary
#print axioms Q110TowerFlat.silent
#print axioms Q110TowerFlat.flat
#print axioms Q110TowerFlat.loop
#print axioms Q110TowerFlat.necessary
LEAN
```

The optional [measurement](measure.py) reads the existing
[C175 export](../seventeen/attempt.md) and checks its digests.
Use the first failed condition in the displayed column order.

| Input | Silent y | Higher kind | General arrow | Fixed arrow | Other syntax |
| --- | ---: | ---: | ---: | ---: | ---: |
| Target | 244 | 113 | 41 | 0 | 6,899 |
| Excluded | 135 | 39 | 9 | 4 | 27,019 |

A failed condition for an excluded term does not establish a target
typing since the implication can require positive typing. The next
question is how the conditions change when the seed is a closed lambda.
