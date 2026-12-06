# Mixed unreduced supplier scheme

## Target

For a selected closed supplier `W` in the linked two-conflict setting, use
`Q084SupplierSpine.selectedBinder` to obtain the unique selected unmatched
frame `j`. With `D = nodes W`, prove the common strict declaration

```text
prefixTy j (callerScheme D (frames.length - 1 - j + (D - finish.pending)))
```

for the unchanged `W` in every kind and term context.

## Induction invariant

Walk only through function children and lambda bodies. A state carries the
actual pending argument types `xs` and the current raw scope/environment.

- At an application, type its argument first in the current context, prepend
  the resulting proper type to `xs`, recurse into the function, then replay
  the application.
- At a lambda with `xs = a :: rest`, extend the term environment by `a` and
  type the body with `rest`; no generalization crosses this matched lambda.
- At an unmatched lambda (`xs = []`), lift the existing term environment with
  `Ty.rename Nat.succ`, bind a fresh `Ty.var 0`, and use `SystemF.gen`. The
  pending list is empty here, so only `properRen` and `prefixRen` are needed.
- At the distinguished unmatched frame, bind
  `prefixTy D (Ty.var 0)` under the fresh result variable. Its terminal
  variable consumes exactly its pending list, leaving
  `prefixTy (D - p) (Ty.var 0)`.
- Every off-path argument is typed by `Q081FiniteArguments.synthesize` in its
  actual scope and ambient environment; no beta expansion is used.

The unmatched frames before the distinguished frame contribute the outer
`prefixTy j`. Frames after it contribute the residual prefix in the
`callerScheme` codomain. Matched lambdas contribute only their actual
argument arrows and are consumed by the surrounding applications.

## Validation

Compile the isolated module and run `leanchecker`. Keep the theorem scoped to
the scheme; graph route construction remains owned by Q084/Q087 integration.
