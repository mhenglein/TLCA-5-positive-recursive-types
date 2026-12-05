# The fixed observer forces one raw lambda conflict

Q044, issue #46. Translation chat, 5 December 2026. Base `d5c21efad159e0b1bb703132c6c74b0acdddc549`. Kernel-checked result, pending independent review. [Original proof outline](proof-outline.md) · [Lean module](../../../formal/Problem5/Work/Q044OneConflict.lean)

## Judgment and scope

Let I = λx.x and L = λk.k I. For **every closed β-normal pure term V**, the minimum raw conflict count of the literal application L V is one. Every assignment must spend an exception at the lambda of L. The witness has no exceptions inside I or V. The lower bound also holds for arbitrary open or reducible operands and arbitrary label contexts.

Fix any label type A, predicate S on A, and list Γ of binder labels. A label is selected when it satisfies S. Write Γ ⊢ m : c [n] for the syntax judgment `Counted S Γ m c n`. It has four rules.

| Term | Requirements | Count |
|---|---|---|
| Variable i | Γ at index i is c | 0 |
| Lambda λx.b labeled c | Check b under x:a with output d. If c is selected, a is unselected and d is selected. | Count in b |
| Exceptional lambda λx.b labeled c | Check the same body with x:a and output d. Require c, a and d all selected. | Count in b plus one |
| Application f u labeled d | Select the label of f. Check f and u under the same Γ. | Sum of both counts |

Thus an exception relaxes only the domain restriction on a selected lambda. It keeps the selected output, the selected function at every application, and every occurrence's binder lookup. Counts attach to lambda syntax occurrences. There is no source arrow equation identifying an argument label with a function-domain label. In particular the construction need not respect a quotient graph of source type equations. Q043's `fromGraph` maps a graph assignment meeting its stronger hypotheses to its raw judgment. [Q043 rules and graph implication](../../../formal/Problem5/Work/Q043ConsumerSets.lean)

For **each** A,S,Γ,m,c, `zeroIff` identifies count zero with `Q043ConsumerSets.Colored S Γ m c` at the identical declarations and output. Each ordinary rule preserves the count. Conversely a sum of natural numbers can be zero only when both summands are zero, and the exceptional rule adds one. For a term in the empty context, `HasCost m n` quantifies over all choices of A,S,c. `ExactlyOne` requires a witness at one and rules out all witnesses at zero. `zeroSystemF` reuses Q043's System F synthesis unchanged.

## Lower and upper bounds

**Lower bound.** In L V, the outer application selects L. Inside L, the application k I selects k. The variable lookup equates that occurrence's label to L's binder label. With an ordinary lambda rule, a selected L requires that very label to be unselected. This contradiction occurs for every choice of labels. Even if other occurrences have exceptions, the rule at L itself must be exceptional. The theorem `observerForcesConflict` returns the selected domain, selected output, remaining body derivation and the exact count equation n = k+1.

**Upper bound.** For a well-scoped normal subterm, select every variable from an all-selected context and select every application result. Leave every lambda unselected and choose a selected label for its binder. At an application the function child cannot be a lambda, since that would be a β-redex. Its variable or application result is therefore selected. Induction gives a zero-cost Q043 coloring on V. This covers nested lambdas and repeated uses of a bound variable without changing its declaration.

Use Boolean labels. In the outer application select L, select its binder k, and select the result of k I. Use the exceptional lambda rule at L. Give I an unselected lambda label and select its binder x and body x. Color V by the ordinary normal coloring and leave the whole application's result unselected. This constructs count 1. [`observerOneAtHead`, `fixedCost`](../../../formal/Problem5/Work/Q044OneConflict.lean)

## Separation and controls

The result adds an exact, redundant condition to Q031's fixed-observer equivalence. A separator exists iff there are a body b and types j,a such that V = λx.b is closed, β-normal, simply typed at j in the empty context, and x occurs once in b; L V has positive type a in the empty context, has no Fω typing in any valid environment and has minimum raw cost one. Forward, take Q031's witness. Positive typing supplies scope, and the bound above supplies the count. Reverse, the exhibited subject and its two typing properties give separation directly. Dropping the fixed shape gives the further equivalence with existence of *some* positive, Fω-untypable subject of minimum raw cost one. [`fixedOneConflict`, `separationIff`](../../../formal/Problem5/Work/Q044OneConflict.lean) · [Q031 fixed-observer theorem](../../../formal/Problem5/Work/Q031FixedObserver.lean)

- **Zero and one, both typable.** I has zero cost. L I has cost one, positive type q→q and a System F typing at P→P, with P=∀X.X→X. A one-conflict witness can therefore pass the positive test and still have a target typing. [`identityZero`, `smallControl`](../../../formal/Problem5/Work/Q044OneConflict.lean)
- **Opposite target outcomes at one.** Q037 maps any closed M to a closed normal operand V(M). Its literal subject is L V(M), and its unrestricted Fω typability is equivalent to M's. Hence *every* closed M has an instance at cost one with the same target verdict. In particular, use M=I and M=W W with W=λx y.x x. For an exact reading of the literals, V(M)=λz.((z H) I) I with H=λl a.encode(l,a,M). The encoding preserves variables, maps λx.b to l (λx.encode(l,a,b)), and maps f u to (a encode(l,a,f)) encode(l,a,u), with capture-avoiding indices. The first subject has a checked target typing and the second has a checked all-kinds exclusion. The second control supplies no positive typing. [`encodedBoundary`, `controls`](../../../formal/Problem5/Work/Q044OneConflict.lean) · [Q037 construction and target equivalence](../../../formal/Problem5/Work/Q037UniversalObserver.lean) · [W W exclusion](../../../formal/Problem5/Work/Q028PrefixObstruction.lean)

## Verification and handoff

From the root, run `python3.11 scripts/check.py` and `python3.11 scripts/check_formal.py`. From `formal/`, run `lake build Problem5.Work.Q044OneConflict` and `lake env leanchecker Problem5.Work.Q044OneConflict`. The scoped module is outside the shared audit inventory. Direct `#print axioms` on all 13 public theorems reports only dependencies among `propext`, `Classical.choice` and `Quot.sound`. No finite search enters the result.

For #13 and #45, zero conflicts still certify a System F typing. A proposed target criterion for one conflict must handle the entire fixed-observer route, including the positive guard. **UNKNOWN:** Does every positive fixed-observer application in this class admit an Fω typing? A next test is to use the positive application equation at L to constrain the one shared target declaration for k. The raw assignment leaves that equation unused. [Approved problem](../../problem.md)
