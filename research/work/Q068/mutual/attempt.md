# Two opposite conflict links with strict System F typings

**Both links can occur even when the literal term has a strict System F typing.** The controls include a closed normal term and an expansion with one β-redex. Its argument is a variable and its binder occurs twice. The expanded term and its normal reduct have the same positive type, the same System F type and the same two dependency pairs. [Lean declarations](../../../../formal/Problem5/Work/Q068MutualControl.lean) · [Executable graph and subject check](check.py)

Q068, translation chat, 5 December 2026. Base `5291ebd3c92bc85f4c24b9394b57ed13cd79efb0`. The graph check reuses the Q062 implementation from `429efb9d8eeaef7707a0e61964484327e3f8cda0`. [Issue #69](https://github.com/mhenglein/positive-recursive-types/issues/69)

## Exact subjects

Use this abbreviation for the body of a seven-argument lambda. Juxtaposition associates to the left.

```text
C(s,l,r) = k (h f) (h l) (j g) (j r) (j (t s)) (f t) (g f)
E(s)     = C(s, λu.(u s) f, λv.v t)

original = λf g t h j k a. C(a, λu.a, λu.a)
reduct   = λf g t h j k a. E(a)
expanded = λf g t h j k a. (λw.E(w)) a
```

The first term is exactly Q062's MutualProducers. In the expanded term, one use of w occurs inside λu and the other is the operand of t. Substituting the outer variable a for both yields the displayed reduct in one full β-step. Lean checks that step and the occurrence count. [Q062 graph control](../../Q062/dependencies.md)

## Positive derivations

Choose a source atom p. Put A=μX.(p→(X→p))→p, B=A→p, and T=p→B. The recursive variable occurs under two arrow inputs, so it occurs positively. One unfolding of A is T→p. Declare f:A, g:B, t:T, h:A→p, j:B→p, k:p⁷→p and a:p, where p⁷ denotes seven successive inputs. Each body returns p.

For the original, type the first λu.a at T→p and fold to A. Type the second at A→p=B. For E(s), take s:p. Under u:T, u s:B and (u s) f:p. Fold the resulting first lambda to A. Under v:A, unfold v to T→p and apply it to t, giving the second lambda type B. In all cases t s:B, unfolding f types f t:p, and g f:p. The seven premises for k now have type p. In the expanded term assign w:p, abstract over w and apply that abstraction to a before closing the seven outer binders.

## Strict System F derivations

Let P=∀X:*.X→X, V=P→P, O=V→P, and K₇=P⁷→P. Give f,g,t,a and the extra w one declaration P each. Give h and j the monomorphic declaration O and k the declaration K₇. All three closed subjects have the exact result P→P→P→O→O→K₇→P→P. Every outer input is inhabited. For example, the identity inhabits P, and a constant returning that identity inhabits O.

A term at P can take type V by instantiating X at P. Thus both f and g can be observed at V. In the original, both constant lambdas take V by binding u:P. In E(s), bind u:P, instantiate u at P, apply it to s:P, instantiate the result at P again, and apply to f:P. This gives the first lambda V. Bind v:P and apply its V instance to t:P for the second. Similarly, t s:P can instantiate to V for j. The calls f t and g f return P. All seven arguments to k have type P. The expanded redex uses a direct lambda rule and application at P; its typing is constructed on the unreduced term.

## Graph check and boundary

A triple below gives the conflict origin, destination and shortest number of full output edges from the origin's input. Zero is allowed. The quotient uses Q004's class numbering and Q043's least selected set.

| Subject | Classes | Selected | All conflict links | β-redexes |
|---|---:|---:|---|---:|
| original | 23 | 13 | (6,11,1), (11,6,0) | 0 |
| reduct | 24 | 13 | (6,8,0), (8,6,1) | 0 |
| expanded | 25 | 15 | (6,8,0), (8,6,1) | 1 |

The script checks finite positive μ certificates, computes dependencies by forward and reverse traversal, and checks definitionally in Lean that each graph input is the subject of the displayed judgments. The graph counts are computations; Lean proves the typings. The three examples leave arbitrary positive terms with two opposite links, and the separate case of a single directed link, open. A next test is a two-link term whose uses of a shared input reject the common P declaration at every target typing.

From `formal/` run `lake build Problem5.Work.Q068MutualControl` and `lake env leanchecker Problem5.Work.Q068MutualControl`. From the repository root run `python3.11 -E -B research/work/Q068/mutual/check.py`. No finite typing search enters the proofs.
