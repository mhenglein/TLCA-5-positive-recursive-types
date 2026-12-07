# TLCA Problem 5

Does there exist a pure lambda term that admits a type in the simply typed lambda calculus with positive recursive types and admits no type in Curry-style System Fω? Paweł Urzyczyn submitted the question in 1993. The [TLCA statement](../sources/originals/TLCA5.pdf) fixes the comparison.

## Quantifiers

A subject M is a finite unannotated expression made of variables, application and abstraction, up to renaming bound variables. Use the identical subject on both sides. Allow open terms with a finite term context. Contexts, types and constructor environments on the two sides are independent. The positive judgment uses ordinary arrow types, type variables and μp.τ when p occurs only positively in τ. An arrow input reverses sign, an output preserves it, and an absent variable passes the test. Fold and unfold reassign a type to M without changing M. Use capture-avoiding substitution.

On the other side, quantify over every well-formed Fω kind context, term context and result type. Kinds range over * and arrows of arbitrary finite order. Universal types can bind constructor variables. Type abstraction and instantiation in the derivation leave the Curry-style term unchanged. Term rewriting, coercion insertion, adding recursive types to Fω, or finding an extension in which M has a type would change the comparison.

In symbols, a yes answer proves ∃ M, PosTypable(M) ∧ ¬ OmegaTypable(M). A no answer proves ∀ M, PosTypable(M) → OmegaTypable(M). The negative judgment in the first formula rules out every Fω derivation. A witness in a fragment of the positive system suffices if that fragment embeds without changing terms. A bound on kinds or proof height on the Fω side requires a completeness theorem for the proposed witnesses.

## Baselines

- TLCA reports 22K typable in both systems, with 2 the Church numeral and K the first projection. It separates the recursive system from System F only.
- λx. x x goes in the opposite direction. It has a System F typing and contains a self-application forbidden by positive recursive typing.
- The published Fω-untypable example reproduced in [KW-FSD, §4.2](../sources/originals/KW-FSD.pdf) contains λo. (o o) o. Any replacement must earn its own untypability proof.
- Mutual application gives a positive type cycle. [Controls.lean](../formal/Problem5/Controls.lean) gives derivations in both draft calculi for λf g h. h (f g) (g f).

## Formal status

**Yes.** Lean proves `Problem5.Target.Separation` with a closed 28-node term. With `R = μX.o → X`, the term has positive type `o → R → R` in the empty term context. The same term has no Curry-style Fω typing at any result type in any well-formed finite environment. This witness also refutes `Problem5.Target.Inclusion`. [Four-page proof](../paper/separation.pdf) · [Lean separation theorem](../standalone/Problem5/Paper.lean#L95-L112) · [Refutation of inclusion](../formal/Problem5/Solution.lean#L25-L29)

The positive derivation uses the fold and unfold rules above. On the Fω side, every typing in a well-formed finite named context gives an indexed typing of the same term. This implication transfers the impossibility result to the named rules. [Named positive derivation](../standalone/Problem5/Work/Q109Witness.lean#L50-L67) · [Named Fω translation](../standalone/Problem5/Work/Q006NormalAssignment.lean#L311-L320)

The source statement above governs the project. A change to its interpretation needs a written source comparison.

See the [research plan](PLAN.md), [source guide](../sources/README.md) and [issue ledger](INDEX.md).
