# Q091 captured outer parameters

## Question and scope

Issue #93 asks whether the Q084/Q085 reconstruction can allow the selected
supplier `W` to use variables captured from its enclosing context. The first
target is a genuinely open supplier whose function/body spine ends at an
external variable, while every captured variable comes from an enclosing
lambda with no pending argument.

The claim must use the real client term context. It must not assert
`∀ d g, SystemF d g W scheme` with `g=[]` when `W` is open. The intended
statement instead supplies the captured declarations in `g`, checks their
properness, and preserves their de Bruijn positions through each nested lambda.

## Planned checked result

Prove a concrete terminal-external control of the form

```text
C[(λx.b) W]
```

where `C` binds an external `y`, `W` contains a function/body path ending at
`y`, and the occurrence of `y` has zero pending arguments. Give `y` a declared
proper System F type in the enclosing context and derive a strict typing of the
unchanged term. The derivation must show the captured type remains in the
environment under every lambda crossed by the path.

The structural boundary to test is:

1. At an external-head terminal, the local `SystemF.var` premise reads the
   captured declaration at its actual de Bruijn index.
2. At a nested lambda, the local declaration is prepended and every captured
   type is renamed with `Ty.rename Nat.succ`.
3. At an application, the function and argument are typed in the same real
   context; no closed-term weakening is assumed.
4. A pending external variable is excluded from this first theorem. If the
   external occurrence is reached with pending arguments, record that as a
   separate obligation rather than silently assigning it a package type.

## Falsification target

The proposed context invariant is false if it claims that an arbitrary captured
variable can always receive `packageTy 0`, or that every open `W` has one
context-independent scheme. A useful counterexample would be a captured `y`
whose fixed declaration is not a package and whose terminal occurrence is
applied. The control must preserve the exact de Bruijn binding and distinguish
the positive selected set before and after producer pruning.

## Validation

The Lean module will live under `formal/Problem5/Work/Q091Captured*.lean` and the integrator will add public results to the axiom audit. Run its direct Lean check, the relevant
formal build/checker, `git diff --check`, and the repository research checks.
Record the exact theorem judgment, context, source term, and remaining limits in
`attempt.md` after the first checked result.
