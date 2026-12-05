# A sole conflicting input between two output components

Q045, issue #47, coordinator, 2026-12-05. Base `d5c21ef`. The general target question is open.

## Source theorem

Let S be a set of graph classes. From a selected producer follow a child only when that child is selected. If r is the only producer where an input step is possible, a path back to r would first reach r along outputs. With the initial input this gives a closed walk of odd parity. `noReturn` proves the impossibility for any assignment satisfying the graph equations, even an infinite graph. `sourceNoReturn` transfers it through explicit support from any literal positive derivation. In particular the exceptional input crosses between different strongly connected components of the selected producer graph. The origin can still lie on an output cycle.

## Literal controls

Use the helper q to form a result from two uses of the same function. Both closed terms have exactly one conflict on the raw sites and on the least source quotient. Both survive the previous mixed-cycle filter. Lean checks positive and target typings of their identical syntax.

- **Conflict outside the cycle.** λg x h k j. k (h g) (h (g x)) (h (λb.g)) (h ((λu.j (u x) (u x)) g)). Only the outer binder g needs type ∀X.X in the target certificate.
- **Conflict on a cycle.** λf g x h j k q. k (h f) (h (f g)) (h ((λw u.q (u w) (u w)) x)) (j g) (j (g x)) (j (λb.g)). The source component equations include F=G→F and G=X→G. The exceptional input leaves F for G, which cannot return through selected producer edges. The initial redex duplicates its argument. The target certificate marks the outer f and g polymorphic. This rules out using a single such conflict on a mixed cycle as an untypability certificate.

Running `python3.11 -E -B research/work/Q045/check_controls.py --lean` builds the graphs, checks both counts and cycle memberships, replays the finite μ certificates, and elaborates separate positive and Fω judgments for the two terms. The target certificates use arrows and ∀X.X with only proper-type instantiations. The same script checks the whole saved 35-term fixed-observer frontier and 224-term S/K frontier. Their quotient counts are respectively six and 19 through 27. All 35 have just one conflict before the arrow equations are imposed.

## Remaining obligation

Show how to assign one input type that all its incoming values admit and that supports every use of the bound variable. The no-return lemma permits working first in the component containing the input. Issue #48 studies common finite-spine types for its arguments. A common type for incoming expressions still has to support captures and repeated applications of the single declaration. [No-return proof](../../../formal/Problem5/Work/Q045ConflictOrder.lean) · [Checker](check_controls.py) · [Issue #47](https://github.com/mhenglein/positive-recursive-types/issues/47)
