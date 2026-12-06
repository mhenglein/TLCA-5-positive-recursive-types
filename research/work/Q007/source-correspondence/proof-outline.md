# Q007 source correspondence: proof outline

## Question

Does the implemented positive judgment describe the source rules in TLCA5,
including finite open term contexts, rather than only a copied de Bruijn
inductive relation?

## Primary rule reading

TLCA5, p. 1, gives only the two type-assignment rules

```text
Gamma |- M : tau[p := mu p.tau]       Gamma |- M : mu p.tau
Gamma |- M : mu p.tau                 Gamma |- M : tau[p := mu p.tau]
```

and requires `p` to occur only positively in `tau`.  The displayed rules
reassign the type of the same subject.  They are not a separate global type
equality rule.  URZ-LECTURE13, slides 9--11, gives the same polarity equations
and the control `alpha = mu p.(q -> p)`.

## Implemented bridge

1. `Named.Ty`, `sameSign`, `valid`, `Scoped`, and `Naming` provide a named
   type syntax and alpha-normal named-to-de-Bruijn relation.  `Naming` requires
   recursive binders to be fresh for their finite surrounding name context.
   `namingScoped`, `namingSign`, `namingValid`, and `namingValidTrue` are
   kernel-checked for arbitrary finite contexts; the sign proof uses context
   `Nodup` to make name-to-index lookup injective.
2. `encode` and `mapContext` give the deterministic translation for an
   alpha-normal named context.  `namingCanonical` proves the expected
   `Naming env t (encode env t)` witness from `FreshScoped env t`, and
   `encodeValid` transfers source validity to `Positive.valid`.
3. `HasType` is a named source-facing relation over the repository's raw
   de-Bruijn term.  Its `fold` and `unfold` constructors use
   `NamedSubst.unfold`; `ContextNaming` and its lookup lemmas formalize finite
   open context alignment.
4. `FreshCoreTyping` is the explicitly alpha-normal fold-free source fragment.
   `freshCoreTypingToCore` embeds it in `CoreHasType`, while
   `freshCoreToPositive` proves a genuine one-way derivation translation to
   `Positive.HasType` for arbitrary finite open term contexts.  The theorem is
   not a renamed copy of `Positive.HasType`: its source side uses named types,
   named context lookup, and a separately proved `Naming`/polarity interface.
5. `positiveFoldRule` checks the local target fold rule.  `namedFoldToPositive`
   combines it with the source translation, but takes the exact missing
   substitution equation as a premise:
   `encode env (NamedSubst.unfold name body) =
   Positive.unfoldBody body'`.
6. The follow-up checked a precise alpha-renaming failure of the current named
   substitution.  `collisionBody := mu 1.(var 0)` is fresh under `[0]`, but
   `NamedSubst.unfold 0 collisionBody` is not `FreshScoped []`; consequently
   `collisionUnfoldNoNaming` proves that no `Naming` witness exists for that
   exact named syntax.  Nevertheless `collisionDeBruijnSubstitution` proves
   by reduction that its de Bruijn encoding is exactly the target
   `Positive.unfoldBody`.  `collisionRepaired` renames the colliding inner
   binder to `2`; `collisionRepairSameEncoding` and
   `collisionRepairedNaming` check the local alpha-repair.

## Known risk and stopping rule

The printed TLCA5 statement does not specify alpha-conversion, freshness, or
the exact named substitution convention.  The checked module therefore does
not claim a full two-way paper correspondence.  In particular, it does not
silently assert the substitution equation above, nor does it reconstruct names
from every de-Bruijn type.  The collision theorem shows why an alpha step is
not optional: the existing raw named substitution can leave the alpha-normal
fragment even though its de Bruijn encoding is correct.  A general theorem
must freshen inserted binders, as the checked `collisionRepaired` control does
locally.  The remaining gap is explicit in the type of `namedFoldToPositive`,
rather than hidden in a copied typing relation.

## Validation

Compile `formal/Problem5/Work/Q007.lean` with the pinned Lean toolchain.  Check
the source-facing definitions over arbitrary finite contexts and derivations.
The local check is:

```sh
cd formal
lake env lean Problem5/Work/Q007.lean
```

On the contribution branch this exits successfully with no warnings.
