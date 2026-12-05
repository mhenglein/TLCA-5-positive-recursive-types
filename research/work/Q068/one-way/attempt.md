# Reconstructing a shared polymorphic argument

**Proved.** Consider a raw client B of a shared parameter k. Require every occurrence of k to have an immediate argument. Other applications and lambdas are unrestricted. Replace each marked k U by λz.U′, where z is fresh and U′ is the recursively transformed U. Call the result E. In any well-kinded term environment, (λk.B) K has **exactly the same Fω types** as E. A single declaration ∀X Y.X→Y→X suffices across all uses, including calls whose results escape as functions. [Lean proof](../../../../formal/Problem5/Work/Q068OneWayK.lean)

## Terms and proof

The grammar of B has ordinary variables, unrestricted application and abstraction, and a marked call on an arbitrary client operand. The k binder is separate from ordinary indices. The function `surface` inserts it at its actual depth. The function `expanded` shifts the old variables past each fresh z. Neither operation duplicates U. The two type variables X,Y have kind *. Every surrounding target generalization can choose an arbitrary finite kind.

For the backward direction, replay a derivation for E. At the arrow introduction for a marked λz.U′, the original derivation types U′ at some T in the extra z:A environment. Transport the lookup of every retained variable past z. In the rebuilt environment, reconstruct U:T, instantiate the shared k at T and A, and apply it to U. The result is A→T. If the requested type involves outer generalizations, instantiations or conversions, replay those rules in order. Under kind generalization the shared declaration is closed, and the other variables shift together. Ordinary applications and abstractions retain their rules. The enclosing lambda and application can now accept **any** supplier having that declaration. The forward implication for the literal K uses capture-avoiding β-contraction and Q015 subject reduction, with the same result type and environment. No subject expansion axiom is needed.

For closed E whose least producer graph has no links, `ofNoLinks` applies Q071 to E and reconstructs the original application. This criterion allows arbitrary nonnormal client syntax and any number of uses. It supplies an Fω result for the original literal term even if the original graph itself has links. The original `Q074Iterator` family uses the marked-call rule repeatedly. [One-way family](../../../claims/C085.md)

The unrestricted positive two-head question is open. The graph hypothesis alone does not place all occurrences of a chosen parameter under application as a function, nor does it provide the shared K declaration for an arbitrary supplier. The argument only transfers an available typing of E. It does not establish that every E is typable.

## One contraction inside a program

`inverseKContraction C c good ht` takes a typing of the **immediate** reduct C[B[K/k]], before any of the K calls have contracted. Contracting those calls preserves the whole type. Reconstruct them through the same C using `Replay.inContext` and `Replay.restore`. Thus Q076's strict System F typing of the whole reduct can be embedded directly in Fω for a guarded K site. No graph test on the deeper expansion is required for that application. The `Replay` relation also permits several such sites in sequence. [One-contraction API](../../../../formal/Problem5/Work/Q068OneWayK.lean)

For a branched example, take λh a.(λk.h (k (k a)) (k (k (k a)))) K. The source has a positive recursive typing, and the least producer quotient gives just 5→6 at distance zero. The transformed λh a.h (λz w.a) (λz w v.a) has no conflicts and is simply typable. Replacing the second argument of h by bare k preserves the positive graph pattern but violates the guard. These are four fixed checks including the identity collector below. They are not a size census. [Literal graph replay](controls.py)

## Constructor-polymorphic suffix

Write prefix₀(T)=T and prefixₙ₊₁(T)=∀Y.Y→prefixₙ(T), with fresh Y. In scope of a fresh R, allow any proper suffix expression B(R), including types with free outer constructors. Put L(n,B)=∀R.prefixₙ(B(R)). The middle interface is

    M(k,h) = ∀F:*→*. L(k,F) → L(h,F).

For every p and B, `applyOffset` derives f u:L(h+p,B) from f:M(k,h) and u:L(k+p,B) in the same environment. Instantiate F at λR.prefixₚ(B(R)). Constructor β-conversion and prefix concatenation identify the domain and result. This argument allows the consumer to choose a different p and B at every occurrence of one bound f. A single interface types the literal Church n at M(k,k+δ)→M(k,k+nδ). Its body specializes the shared input at offsets 0, δ, …, (n−1)δ. The theorem includes zero and uses no reduction of the numeral. [Offset, iteration and opacity proofs](../../../../formal/Problem5/Work/Q068OneWaySuffix.lean)

The literal suppliers K and λx.x I type respectively at M(k,k+1) and M(k+1,k) for every k. The second spends a slot with an actual operand. After the last available slot the generic suffix F R is rigid. The checked `opaqueNotArrow` says a variable declared there cannot have *any* arrow type in that kind environment, even with unrestricted Fω conversion. To use the construction for arbitrary terms one still needs an adequate prefix at every call and a uniform result interface for each actual producer. Multiple independently quantified constructor parameters for a general β-normal producer are separate coordinator work.

## Counterexample to exact-type replay for arbitrary suppliers

Take M=λa c.(λx.c x x (x a)) I, with I=λv.v. The immediate contraction at the selected operand gives N=λa c.c I I (I a). This is a closed, ordinarily simply typable example. Q071's finite quotient has nine classes, exactly two conflicting heads 5 and 6, and the single direct link 5→6. The operand I is selected because x is applied to a. The two bare occurrences are passed separately to c. [Literal terms and typing proofs](../../../../formal/Problem5/Work/Q068OneWayBoundary.lean) · [Graph replay](controls.py)

Put P=∀X.X→X, O=∀X.X and C=P→(O→P)→P→P. In strict System F, N has type P→C→P. The first copy of I has type P. The second copy takes z:O, instantiates z at P and returns it unchanged. The last copy takes a:P and returns it at P. In full Curry Fω, for **every** kind environment d and result type T, M has no closed-term-context typing at P→C→T. The proof wraps a hypothetical M with one extra collector λs t z.c s t, supplying I for a. Five explicit β steps recover the original Q017 collector λc.(λx.c x x) I while retaining the shared binder. This would type that collector at its forbidden signature. Q017 proves the exclusion for arbitrary kinds and arbitrary outputs. [Collector theorem](../../../../formal/Problem5/Work/Q017CommonArrows.lean)

M still types strictly at P→(E→E→P→P)→P with E=P→P. All three uses then share the monomorphic declaration x:E. Consequently Q076's existence of a strict reduct typing cannot justify lifting **every** such typing to the original. The proof leaves open whether at least one compatible result type and environment always exist for arbitrary one-way terms.

The finite labels also have a logical check independent of the table. `atMostTwo` bounds the original principal conflict heads by the applied abstraction and the literal I. `uniqueLink` proves those heads distinct and characterizes every ordered link. `operandSelected` proves selection of I at the exact redex. The proof maps the principal graph to five labels, inspects which actual lambda sites can conflict, and constructs the direct link by annotation inversion. The numerals 5 and 6 and the count of nine total classes come from Python. [Principal graph proof](../../../../formal/Problem5/Work/Q068OneWayGraph.lean)

## Replay

Base `e9842705a1ba71d612303dc95a6ed1fbf5492d71`. From `formal/`, build the Q068OneWay modules with Lake and run `lake env leanchecker` on each module. From the repository root, run `python3.12 -E -B research/work/Q068/one-way/controls.py --lean`. It checks the numerical graph results and the boundary term's definitional equality with the literal Lean subject. The graph checks range only over the four named inputs. The typing and suffix theorems are unbounded.

For an arbitrary closed supplier, a separate ordinary proof gives an exact-type inverse when the copies in a reduct derivation have syntax-directed three-rule derivations. This covers every simply typed contractum with at least one copy. It permits bare uses and different higher-rank types at different copies. The fixed-input failure above shows why strict System F typability of the contractum alone does not supply this premise. [Construction of the common scheme](simple-copies.md)
