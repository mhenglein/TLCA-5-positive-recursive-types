# Q081 independent non-normal head

## Checked result

This branch proves the independent-argument subcase of #83.  Let

```text
W = λh. h U₁ ... Uₘ
```

and assume that every supplied argument has a strict System F typing in every
kind and term context:

```lean
∀ u, u ∈ us → ∀ {d g}, ∃ a, Proper d a ∧ SystemF d g u a
```

when `us.length = m`.  The theorem `unaryValue` in
`formal/Problem5/Work/Q081Independent.lean` proves

```lean
∀ {d g}, SystemF d g (.lam (apps (.var 0) us))
  (callerScheme m 0)
```

without a normality assumption on any `Uᵢ`.  The helper `applyIndependent`
replays the finite `prefixTy m R` telescope by instantiating one slot at the
proper type chosen for each argument.

The theorem `leadingUnaryValue` exposes the uniform API needed for arbitrary
leading binders.  For `pre`, `post`, and `W = λh.h U₁...Uₘ` it proves

```lean
∀ {d g}, SystemF d g
  (leading pre (.lam (leading post (apps (.var post) us))))
  (prefixTy pre (callerScheme m post))
```

under the same independent-argument premise.  It uses
`Q080PrefixContexts.around`; all leading parameters other than the selected
head receive fresh proper types.  The selected head is read at index `post`.

`unaryOriginal` and `leadingUnaryOriginal` compose these value derivations
with `Q080DelayedHeads.headOriginal`.  They preserve the source-side premises:
positive strict typing, `AtMostTwo`, and selected supplier operand.  Thus they
prove the unchanged original client term has a strict System F typing whenever
the stated uniform argument premise holds.

## Concrete non-normal control

The definitions `nonnormalArgument` and `nonnormalSupplier` are the literal
terms

```text
nonnormalArgument = (λz.z) (λv.v)
nonnormalSupplier = λh. h ((λz.z) (λv.v))
```

`nonnormalArgumentValue` gives the closed argument a strict type in every
context, and `nonnormalSupplierValue` proves its `callerScheme 1 0` type.  The
argument contains a beta-redex, so this is a genuine non-normal supplier
control rather than a restatement of the normal-value theorem.

## Verification

From `formal/`:

```text
lake build Problem5.Work.Q081Independent
```

passes with no warnings or errors.  The source branch is based on `de3685a`.

## Boundary

The independent premise is intentionally strong.  It rules out arguments that
need the selected head `h` as a term-context declaration.  It also does not
provide a concrete positive graph/client instance; `unaryOriginal` and
`leadingUnaryOriginal` retain the exact graph hypotheses from
`headOriginal`.  The next source-side integration should supply the uniform
argument typings for closed subterms of the supplier, then invoke
`leadingUnaryOriginal`.  Internally head-dependent arguments remain open.

The integrated proof first removed all target-typing assumptions for closed head arguments in [C098](../../../claims/C098.md). The general [C101](../../../claims/C101.md) then removed closure and independence of the individual arguments as well.
