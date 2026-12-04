# One System F domain for both nine-leaf applications

**Proved.** Both requested pure terms have the same closed System F typing.
Their common root function S takes precisely the same closed input type in
both derivations. This eliminates both proposed TLCA separators.

| Display in the witness file | Literal term with abbreviations expanded below |
| --- | --- |
| `S(SS(SS(SK))(KK))` | S ((D (D (S K))) Q) |
| `S(SS(SS(KK))(KK))` | S ((D (D (K K))) Q) |

Throughout, S=λf g x.f x (g x), K=λx y.x, D=(S S), and Q=(K K).
Every abbreviation denotes its literal syntax tree. Different Q occurrences
may have distinct typings. The term context and kind context at each root
are empty. Only proper-type quantification and instantiation occur.
[Checked common interface and both roots](../../../../formal/Problem5/Work/Q012Nine.lean)

## Closed types

Arrows associate to the right. Define

```text
T       = ∀b:*. b→b
F(Z)    = T→Z
X       = ∀A:*. T→A→T→A
Z₀      = F(T)
Step(Z) = X→F(Z)
```

F and Step are abbreviations in the proof. They introduce no target
constructor abstractions. Both arguments of the outer S have type
F(F(F(Z₀))), which expands to T→T→T→T→T. The outer S takes that
domain and returns (T→T)→T→T→T→T.

## Typing the literal leaves and applications

1. **Supply Q:X.** For fresh A:*, give the second K type A→T→A.
   The first K returns that function and ignores an argument of type T.
   Thus K K has type T→A→T→A. Generalize A in the empty term context.
2. **Type D before giving it a step.** For every closed proper Z,
   D has type Step(Z)→Step(F(Z)). In its operand S=λx h y.x y (h y),
   take x:X, h:T→Z, y:T. Instantiate x at Z to get T→Z→T→Z.
   Then x y (h y):T→Z. This types the operand S at
   X→(T→Z)→T→(T→Z). For the operator S use its ordinary instance
   (a→b→c)→(a→b)→a→c with a=X, b=T→Z, c=T→(T→Z).
   Ordinary application gives the asserted type for the literal S S.
3. **Start with S K.** Put Y=T→T→T. Type the operator S=λf g x.f x (g x)
   with f:T→Y→Z₀, g:X and x:T. At this occurrence instantiate g at T,
   so g x:Y. The operator has type (T→Y→Z₀)→Step(Z₀).
   Its operand K=λx y.x can take x:T, y:Y and return x at Z₀:
   instantiate x:∀b.b→b at T itself. Thus S K has type Step(Z₀).
4. **Start with K K.** Give the second K type T→T→T=F(Z₀).
   The first K returns it and ignores an argument of type X. The result
   also has type Step(Z₀). This is a separate occurrence from the Q in step 1.
5. **Combine.** For either starting term P, apply D at Z₀ to P and then
   apply the other D at F(Z₀) to that result. This gives
   D (D P):X→F(F(F(Z₀))). Supply Q:X. The outer S uses its ordinary
   instance with a=b=T and c=F(Z₀). This gives the closed result above.

The derivation types every application directly. At the K leaf of S K, the
variable x:T specializes at the polymorphic type T itself. The derivation
requires no contraction or expansion of a term redex. The earlier search
that marked up to two binders with ∀X.X did not test the scheme X used here.

## Verification and scope

`commonInterface` proves the three closed premises: the outer S at its
arrow type and each literal argument at that arrow's domain. `bothRoots`
applies the premises. The module imports the existing literal S and identity
scheme. The derivation uses only the variable, lambda, application,
proper-type generalization and proper-type instantiation rules. Both
theorems were compiled and kernel-replayed separately from the shared gate.

Only the two matching JSON trees in the supplied 21-record witness file
were selected. This pass establishes their target typings independently
of their positive-source certificates. No conclusion about the remaining
records or the general TLCA inclusion follows from these two typings.
