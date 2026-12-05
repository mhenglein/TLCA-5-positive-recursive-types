# Why two positive conflict heads cannot link in both directions

**Proved.** Let M be any raw term with a positive recursive typing in the empty term context. If at most two classes in its literal producer-only principal graph conflict, then for every i and j, a link i→j excludes a link j→i. This holds for unreduced syntax with arbitrarily many nested or repeated calls. [Main theorem](../../../../formal/Problem5/Work/Q075OriginTrees.lean)

Q075 and issue #77. Obstruction track, 5 December 2026. Base `e9842705a1ba71d612303dc95a6ed1fbf5492d71`. The graph uses the literal binder links and decomposes equal arrow heads only at classes containing a lambda. A conflict is a selected producer with a selected input. A link starts at that input and follows zero or more outputs of selected producers to the other conflicting head. [Principal quotient](../../../../formal/Problem5/Work/Q071Principal.lean) · [Link predicate](../../../../formal/Problem5/Work/Q071ProducerEdges.lean)

## Which lambda can supply a binder?

Count pending arguments on the path from the root to a syntax occurrence. Start at zero. When entering an application's function, add one. When entering its argument, reset to zero. When entering a lambda body, subtract one down to zero. In `((λx.λy.b) u) v`, the x-lambda sees two pending arguments and the y-lambda sees one. The y-lambda can be the output of a producer even though it has no application as its immediate parent.

For a subterm t, define its capacity by `c(x)=0`, `c(λx.b)=1+c(b)`, and `c(f u)=max(c(f)−1,0)`. At every result site write the smaller of its capacity and pending count. Write zero at each binder. This assigns zero to every argument root and to every variable. Every literal arrow now has the same relation: input zero, output equal to the predecessor of its head. For example, an application with k pending arguments has head label min(k+1,c(f)); taking its predecessor gives exactly the application result label. The relation is deterministic. The labels therefore factor through the least quotient by `Q072CanonicalCut.factorSites`.

Every link starts at input label zero, and output steps preserve zero. A lambda reached with a pending argument has positive label. No principal link can end at its class. That lambda is selected: a function child is an actual call, and descent under a selected lambda propagates selection to its body. If its binder is also selected, the lambda is a conflict with no incoming link. Thus a reciprocal pair on two distinct conflict heads leaves every such binder unselected. Source positivity supplies distinctness even if the two labels were initially allowed to coincide. [Occurrence proof](../../../../formal/Problem5/Work/Q075Origin.lean)

## Why the other binders cannot support a cycle on their own

Assume every lambda with pending arguments binds an unselected class. Give the term a second annotation using finite trees: either a neutral leaf or an arrow with two subtrees. Only arrows are producers. A neutral head accepts any argument and returns neutral. A produced head has its two actual subtrees as its unique endpoints.

Induct on the literal syntax with a stack of pending calls. Each stack entry carries the original argument class and the argument's new tree. The original graph supplies the arrow and selection at each pending call. A context entry pairs each original binder site with its new tree, with the invariant that a selected binder gets neutral.

- At an application, construct the argument tree with an empty stack. Pass that tree and the original call edge to the function. Its stack certificate discharges exactly this application.
- At a lambda with an empty stack, bind the variable at neutral. With a pending call, bind it at the actual argument tree. The pending count equals the stack length, so this binder is unselected. Determinacy at the original lambda matches the call's output to the original body class. Recurse on the remaining stack.
- A variable with no caller retains its declared tree. With a pending call its class is selected. Literal de Bruijn lookup equates it with the corresponding binder class, so its tree is neutral. It can discharge the whole stack. The variable may be duplicated or used under other binders.

The annotation factors through the actual principal graph. Its producers have proper subtrees at both endpoints. Each link takes one strict move into the first input, followed by zero or more moves through output subtrees. Tree size strictly decreases. Pulling size back to the principal graph gives one natural-number rank for **all** links. Opposite links would force both strict inequalities. See `buildTrees`, `rankedIfQuiet` and `noReciprocal` in the [finite-tree proof](../../../../formal/Problem5/Work/Q075OriginTrees.lean).

There is a stronger structural consequence. For **any closed raw term**, a nonempty directed cycle forces a literal lambda with a pending argument, a selected binder, and no incoming link. Its conflicting class lies outside the entire cycle. This is `cycleForcesOrigin`. It needs neither source positivity nor a bound on the number of heads.

## Checks and limitations

The abstract three-vertex control has edges F=(G→o) and G=(F→o), both producers selected, and both links of length zero. It is semantically realized: take F as the interpretation of μX.(X→o)→o and G as F→o. It has exactly two conflicts. This shows why the proof needs the origin of each binder in the term. The control also checks the existing four-head subject against the new lower bound, and verifies the surviving one-way link on each nonzero Q074 iterator. [Checked controls](../../../../formal/Problem5/Work/Q075OriginControls.lean)

From `formal/`, build the three modules and run `lake env leanchecker` separately on `Problem5.Work.Q075Origin`, `Problem5.Work.Q075OriginTrees` and `Problem5.Work.Q075OriginControls`. Read back the statements and dependencies with `#check` and `#print axioms`. The repository issue records the pinned run.

**Open.** Does every closed positive term whose two principal conflict heads have just one directed link admit a typing of the same raw subject in Fω? The finite-tree labels above are graph labels; calls to a neutral leaf need no common simple arrow. They establish the graph obstruction under the stated binder condition and provide no target typing theorem for this remaining case. [Two-conflict question](../../../questions/Q068.md)

The later [quiet typing theorem](../../../claims/C090.md) interprets these same trees in strict System F and locates the unique outstanding binder in a two-head counterexample.
