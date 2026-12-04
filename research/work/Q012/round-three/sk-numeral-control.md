# A 17-leaf S/K control outside System F

**Result.** The literal closed tree M below has a positive-recursive typing
with exactly one fold in its displayed derivation. It also has an Fω
typing. M beta-reduces to the published control (2 2) K. Assuming the
published exclusion of (2 2) K from Curry System F and System F subject
reduction, M has no System F typing. Any sound System F search must leave
this tree without a typing, even though the Fω target accepts it.
[Lean proof](../../../../formal/Problem5/Work/Q012SKControl.lean)

## Subject and reduction

S=λf g x.f x (g x) and K=λx y.x. Each definition below stands for its
entire unshared tree. The two occurrences of N in M count separately.

| Name | Tree | S/K leaves |
| --- | --- | ---: |
| B | (S (K S)) K | 4 |
| I | (S K) K | 3 |
| N | (S B) I | 8 |
| M | (N N) K | 17 |

For N itself, the first two beta steps consume B and I and expose the
lambda. Continue inside it. The following lines group single beta steps.

```text
(S B) I
→² λs. (B s) (I s)
→* λs. (S (K s)) (I s)
→² λs z. ((K s) z) ((I s) z)
→* λs z. s ((I s) z)
→* λs z. s (s z) = 2
```

Indeed B s reduces through ((K S) s) (K s) to S (K s). Also I s reduces
through (K s) (K s) to s. Lean's `numeralReduces` checks all 16 single
steps on de Bruijn terms, including the descent under both binders. Then
reduce the two copies independently by congruence:

```text
(N N) K  →*  (2 N) K  →*  (2 2) K
```

`controlReduces` uses 32 steps inside the two numeral positions. Both
application nodes connecting the numerals and the final K survive. These
are directed beta reductions to the literal endpoint.

## Typing the original tree

Write E(A)=A→A for any valid positive type A. In the simple arrow
fragment N has type E(E(A)). All the following schemas use ordinary
lookup, abstraction and application on the literal S and K leaves.

- I:E(A). Use S with (a,b,c)=(A,E(A),A) in its usual schema
  (a→b→c)→(a→b)→a→c. Its two K operands have types A→E(A)→A and A→E(A).
- B:E(A)→E(A)→E(A). Put D=E(A), H=A→D. The S inside K S has type
  H→D→D. Thus K S:D→H→D→D. The first S of B uses (D,H,D→D);
  its last K has type D→H. Application gives the stated result.
- At (S B) I, use S with (D,D,D), B:D→D→D and I:D→D to obtain
  D→D=E(E(A)). The Lean proof builds this derivation without recursive
  typing rules and then embeds it into the fold-only judgment.

Now take R=μp.q→p with q a free proper type atom, and the empty term
context. The recursive occurrence is positive. Type the left N at
E(E(E(R))) using A=E(R), and the right N at E(E(R)) using A=R.
Their application has type E(E(R)). For K=λx y.x, take x:R and y:q.
Abstraction gives λy.x:q→R; fold this **same subterm** at R and abstract x.
Thus K:E(R). The full M has type E(R). This is the sole fold, and the
proof contains no unfold. `controlOmega` applies the proved fold-only
translation directly to this typing of M.
[Fold-only translation](../indexed-folds.md)

## Published premises and scope

The published TLCA Problem 5 statement, p. 1, names 22K as an example
outside F and credits Urzyczyn (1996) for the positive-recursive example.
It also records Fω typability, citing Urzyczyn (1997). We checked this
statement in the archived PDF dated 4 February 2014. The separate published
metatheorem used here is subject reduction for terms in the type-assignment
cube, specialized to Curry System F, in BLRU97 §2.3, theorem 2.18.
The archived PDFs match the repository manifest checksums.
[TLCA Problem 5](../../../../sources/originals/TLCA5.pdf) · [Subject reduction](../../../../sources/originals/BLRU97.pdf) · [Source manifest](../../../../sources/originals/manifest.tsv)

If M had any System F typing, subject reduction would give (2 2) K the
same typing, contradicting the published exclusion. Lean checks this
implication in `exclusionTransfer` with both premises explicit. The
independent Lean derivation of Fω typability of M uses neither premise.
The search calibration concerns this one exact tree. No finite search or
claim about minimality is involved. TLCA Problem 5 remains open.

## Verification

Direct Lean compilation, a targeted Lake build and `leanchecker` replay
passed for `Problem5.Work.Q012SKControl`. Axiom readback gave none for the
counts, the two reductions, and the conditional transfer. The two source
typing theorems use `propext`. The Fω theorem uses `propext` and
`Quot.sound`.
