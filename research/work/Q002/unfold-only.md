# Same-term translation up to the first essential fold

**Q002 attempt and proof outline.** 4 December 2026, Codex same-term research chat.
Base `54aacf10a3d5de0482f64cc9a37c9eabe3c66a1c`. Bounded pass complete.
No approach ID has been assigned. [Issue #3](https://github.com/mhenglein/positive-recursive-types/issues/3) · [Lean proofs](../../../formal/Problem5/Work/Q002.lean)

## Exact question and result

Can one type assumption support every unfolding depth of the same variable?
**Proved special case.** Every finite positive derivation using lookup, abstraction,
application and unfold translates into a Curry-style System F derivation of the
identical term. Arbitrary nested positive binders are allowed. The result still
holds, with a possibly different result type, if every fold lies outside the
premises of every application. **Ruled-out strategy.** Extending the same type
map to every fold while retaining the translated context and result fails on one
variable. **UNKNOWN.** Inclusion in Fω when context and result may both change.

## Construction and rule coverage

For each free type variable declare a target variable of kind `*`. Extend this
single finite kind context to cover all free variables anywhere in the given
proof and its term context. Define the map on finite type syntax, using fresh
binder names. Translate each assumption in place.

```text
T(q)       = q
T(A → B)   = T(A) → T(B)
T(μp.A)    = ∀p:*. T(A)
T(Γ)(x)    = T(Γ(x))
```

For every fold-free derivation of `Γ ⊢ M : A`, the target is
`T(Γ) ⊢ M : T(A)` in that kind context. The proof is induction on the given tree.

| Source rule | Target construction |
|---|---|
| Variable | Look up the same variable in the mapped context. |
| Abstraction | Translate the body under the same context extended by `x:T(A)`. Discharge that one assumption. |
| Application | Translate both premises under the identical context. The translated domain is exactly the argument type. |
| Unfold | Write `R = μp.B`. Instantiate the translated premise of type `∀p:*.T(B)` at `T(R)`. The result is `T(B)[p:=T(R)] = T(B[p:=R])`. |

The last equality is a substitution identity. Induction on type syntax proves it.
Under a binder, lift the substitution by one variable on both sides. Translation
commutes with this renaming because both binders bind one proper-type variable.
Instantiation changes only the derivation. No constructor conversion or change to
the term is needed. Lean checks the substitution identity in `schemeUnfold`, the
rule induction in `translate`, and well-formedness of the whole mapped term context
in `unfoldOnlyTypable`. The generated derivations use only System F rules.

**Folds outside application premises.** Read from conclusion toward premises.
Keep any fold-free subtree intact. At an outer fold or unfold, discard the rule
and retain the term at the recovered type. At an outer abstraction, rebuild it
with the original domain and recovered body type. If every fold has no application
ancestor, this procedure reaches a fold-free subtree by the first application on
the path. It preserves the source context and yields a fold-free typing at some
result type. Lean checks this argument in `dropOuterFolds` and `outerFoldsTypable`.

## One binder at two depths

Fix the free atom `q`. Set `R = μp.q → p` and `S = T(R) = ∀X:*.q → X`.
The recursive occurrence is positive. Take the literal open term

```text
M = h (x a) ((x a) a)
Γ = h:R → R → (q → R), x:R, a:q
```

Unfold `x:R` to `q → R` in each occurrence. In the right argument, unfold
the intermediate `x a:R` once more. Both arguments to `h` have type `R`,
giving `M:q → R`. A final positive fold also gives `M:R`.

In the target, keep `h:S → S → (q → S), x:S, a:q` throughout. On the left
instantiate `x` at `S`, obtaining `q → S`. On the right instantiate that same
`x` at `q → S`, obtaining `q → q → S`. Two ordinary applications give the
second argument type `S`. The unchanged `M` has type `q → S`. This direct
derivation combines two instantiations from the rule-by-rule proof into one
deeper instantiation on the right. Lean checks both source steps and the explicit
target assignment in `twoDepthsUnfoldOnly`, `twoDepthsFolded` and `twoDepthsOmega`.

## The smallest failed fold

Fix the strategy that requires every positive sequent to retain exactly its
mapped context and mapped result. The following derivation uses the smallest
possible pure subject and only one rule above lookup.

```text
g:q → R ⊢ g : q → R     (lookup)
g:q → R ⊢ g : R         (fold)
```

The demanded target is `q:*, g:q → S ⊢ g:S`. Write `D = q → S`. In the
Curry-style target with constructor β-conversion, every type assignable to this
literal variable in this context is β-convertible to `∀Y₁:k₁ … Yₙ:kₙ.D`, with
each prefix binder vacuous, including the empty prefix. To verify the invariant,
allow any additional fresh kind variables in the environment and induct on a
variable typing. Lookup gives `D`. Generalization adds a fresh binder absent
from `D`. It cannot bind the `q` in the term context. Conversion
preserves the invariant by transitivity. For instantiation, the premise has
an outer universal. Its displayed normal form must therefore have a nonempty
prefix. Reduction under the universal takes its body to the remaining vacuous
prefix and `D`. Substituting any well-kinded argument leaves this normal form
unchanged, since the removed variable is absent. These exhaust the rules for
the literal subject `g`.

This step uses Church-Rosser for constructor β-reduction. One can check the
normal-form comparison in the untyped lambda calculus by representing arrow
with a fresh inert head, and `∀Y:k.B` with a separate inert head for kind `k`
applied to `λY.B`. Constructor abstraction and application use ordinary
lambda and application. This representation respects substitution and sends
constructor β-steps to β-steps. Distinct displayed normal forms stay distinct.
[Kozen, *Church-Rosser Made Easy*, §3, Theorem 3.1](https://www.cs.cornell.edu/kozen/Papers/ChurchRosser.pdf)

The normal form `S = ∀X:*.q → X` has a nonvacuous first binder. With an empty
prefix, `D` has arrow at the root. Neither case can give `S`. This ordinary
proof excludes the demanded judgment even if the strategy retypes `g` from
scratch. Lean checks its positive premise and fold in `variableFold`. The
normal-form exclusion is an ordinary proof only. The literal variable has many
other target typings, including `g:q ⊢ g:q`.

## Boundary checks

- **22K.** In the published construction, `K = λx.λy.x` gets `R → R` by
  folding `λy.x:q → R` under `x:R`. Its translated premise ends at `q → S`.
  Unary target rules appended to that premise preserve the same vacuous-prefix
  invariant. This identifies the failed step in this translation. TLCA5 reports
  that 22K has an Fω typing and has no System F typing. The latter also rules
  out any fold-free positive derivation of 22K by the theorem above.
  [TLCA5, p. 1](../../../sources/originals/TLCA5.pdf) · [URZ-LECTURE13, slide 11](../../../sources/originals/URZ-LECTURE13.pdf) · [twoTwoKPositive](../../../formal/Problem5/Controls.lean)
- **Self-application and mutual application.** TLCA5 excludes `λx.x x` on the
  source side. The checked mutual-application control `λf g h.h (f g) (g f)`
  has a fold-free positive derivation, using unfold on `f`. It is covered here.
  [TLCA5, p. 1](../../../sources/originals/TLCA5.pdf) · [mutualPositive and mutualOmega](../../../formal/Problem5/Controls.lean)
- **Urzyczyn's U.** Its argument `λo.(o o) o` contains direct self-application.
  Replacing that argument changes the subject of the published exclusion.
  [KW-FSD, §4.2, definitions 12–14 and example 4](../../../sources/originals/KW-FSD.pdf)

## Verification

From the repository root, run these checks with Python 3.11 and Lean 4.33.1.

```sh
(cd formal && lake build && lake env lean Problem5/Work/Q002.lean)
python3.11 scripts/check.py
python3.11 scripts/check_formal.py
(cd formal && lake env leanchecker Problem5.Work.Q002)
```

The last command replays this module separately from the shared audit inventory.
Local axiom readback for its ten public theorems found `propext` throughout.
The five theorems `schemeUnfold`, `translate`, `unfoldOnlyTypable`,
`outerFoldsTypable` and `twoDepthsOmega` also use `Quot.sound`. The integrator owns shared imports and
audit entries.

## For Q005 and the next contributor

**Inference.** Every positive derivation of a separator must contain a fold
inside an application premise. One derivation without such a fold invalidates
the proposed separator. Finding a derivation that contains such a fold settles
nothing about other derivations or Fω typings.

For a substitution-based obstruction, start from an arbitrary hypothetical
typing of the *whole* replacement term. For that same assignment, show the
closed substitutes have the types required by the free variables they replace,
in a common kind context (or a justified common extension). Then substitution
preserves the typing. To obtain a contradiction, the substituted term or a
typing-preserving consequence must have an independent Fω exclusion. A
substitute may depend on the hypothetical typing if these obligations hold for
every typing. Closedness alone gives no compatibility proof. Failure at
`g:q → S ⊢ g:S` addresses only one assignment.

For Q005's specific `D = λo.(o o) o` and `V = λx y.(y x) x`, the extra
premise is that **every** candidate typing of the whole term forces an input
type for `D` that also types `V` in that environment. The checkpoint establishes
the contradiction for such input types and gives a typed control containing
`D I`. A single shared input type does not settle the universal premise.
[Q005 checkpoint](https://github.com/mhenglein/positive-recursive-types/issues/6#issuecomment-7421554770)

**Next question.** Suppose the entire positive derivation contains exactly one
fold, its conclusion is the argument premise of an application, and its binder
is `μp.q → p`. Does the literal term always have an Fω typing if the translation
may choose a new context and result? Full inclusion and separation remain open.
The formal claims use the repository judgments. The literature correspondence
remains with Q006 and Q007. No independent review is claimed.
