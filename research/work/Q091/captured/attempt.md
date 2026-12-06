# Q091 captured outer parameters: checked control

## Result

`Q091CapturedHead.lean` checks a concrete open supplier with a captured
external head and an internal erasing redex. The result is deliberately
bounded: it establishes the real-context typing boundary needed by the
one-way reconstruction, but it is not yet a theorem for arbitrary clients.

The terms are:

```text
capturedSupplier = λz. (λw. y) z
capturedClient   = λy. (λx. x) capturedSupplier
```

Inside `capturedSupplier`, `y` is de Bruijn index `2`: the two intervening
binders are `w` and `z`. The occurrence is on the function/body path of the
inner redex and has `pending = 0`. Thus this is a genuine open supplier whose
terminal external head is not a pending argument.

## Checked statements

The module proves:

* `capturedSupplierScope`: the supplier is in scope under one enclosing
  declaration.
* `capturedSupplierOpen`: the supplier is not in scope under an empty context.
* `capturedTerminalIsExternal` and `capturedTerminalInClientIsExternal`:
  the selected terminal occurrences have zero pending arguments.
* `capturedSupplierNeedsCapture`: no `SystemF d=[] e=[]` typing exists for the
  open supplier. This rules out silently reusing an empty-context supplier
  scheme.
* `capturedSupplierType`: for proper types `a` and `y`, the exact judgment

  ```text
  SystemF d [y] capturedSupplier (a -> y)
  ```

  checks in the actual context containing `y`.
* `capturedClientType`: the unchanged whole client has the strict judgment

  ```text
  SystemF d [] capturedClient (y -> (a -> y))
  ```

  when both `a` and `y` are proper. The proof obtains `y` from its enclosing
  declaration, shifts it through the two crossed lambdas, and uses the same
  real context for the application.

The generic `systemFScope` lemma used by the negative result is proved by
induction over the repository's `SystemF` typing rules. It states that any
typed term is in scope for the supplied term environment length.

## What this proves for Q091

The first terminal-external control is kernel checked. Captured variables must
be typed from their actual enclosing declarations. Nested lambdas preserve
that lookup through the ordinary de Bruijn context extension, and applications
do not require the supplier to be closed.

This supplies the local System F fact needed by a future graph reconstruction
lemma for a selected open operand: when the selected external producer has no
pending arguments, its declaration can be threaded as a context parameter.

## What it does not prove

This module has no `Positive.HasType`, `AtMostTwo`, linked-cycle, selected-set,
or producer-pruning hypotheses. It proves one concrete structural control, not
the universal Q084/Q085 reconstruction. It also does not handle an external
head with pending arguments. That case needs a separate statement specifying
the type of each pending argument and how the selected/pruned producer route
uses the enclosing declaration.

In particular, `capturedSupplierNeedsCapture` is a useful guard against an
over-generalized theorem: an arbitrary open `W` cannot be assigned a scheme
under `g=[]`. Any general theorem must carry the enclosing context (or a
closedness hypothesis) explicitly.

## Reproduction

From the worktree root:

```text
cd formal
lake env lean Problem5/Work/Q091CapturedHead.lean
```

The command succeeds with no diagnostics. The file is intentionally not added
to a shared registry in this handoff; integration can register it after review.

The repository's full formal gate also passed on the pinned toolchain:

```text
formal checks: PASS (v4.33.1; 1355 audited declaration(s); kernel replay)
```

The Python infrastructure gate was not runnable in this macOS environment:
`scripts/check.py` requires Python 3.11 or newer, while the available runtime
is Python 3.9.6. This does not affect the direct Lean check or the formal
kernel replay above.

## Genuine selected/link control

The module also checks a stronger subject:

```text
W = λp. p ((λz. y) p)
M = λy. λa. (λx. x a) W
```

Here `y` is still captured at index `3` inside `W`, and its selected terminal
occurrence has `pending = 0`. The outer body calls `x` on `a`, and `W` calls
`p`; these uses are important graph conditions, not comments about the term.

With `A = y -> y`, the source derivation checks

```text
Positive.HasType [] M (y -> (A -> y))
```

The theorem `selectedOperand` derives the actual selected operand class from
the literal laws and the deterministic outer application edge. The theorem
`selectedLink` constructs a `Linked` pair between the outer redex producer and
the supplier-head producer. Both are graph assertions over the repository's
`Literal` quotient, not an assumed label model.

This stronger example closes the main weakness of the first control: it is a
positive source term with a selected open operand and a real one-way conflict
link. It still does not prove `AtMostTwo`, a universal reconstruction, or the
pending-external case.
