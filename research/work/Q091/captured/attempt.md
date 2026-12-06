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

The repository infrastructure gate passed with the installed Python 3.12
runtime:

```text
/opt/homebrew/bin/python3.12 -E -B scripts/check.py
python: 3.12.5; gate: PASS; status: INFRASTRUCTURE_ONLY
```

The formal checker also passed after this module was added:

```text
formal checks: PASS (v4.33.1; 1376 audited declaration(s); kernel replay)
```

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

## Requested two-head external-terminal control

`Q091CapturedTwoHead.lean` checks the exact two-head shape requested by the
coordinator:

```text
W = λp. (λz.y) (p y)
M = λy. λa. (λx. x a) W
```

The terminal `y` is captured from the outer `λy`; inside `W` it is index `3`
and `terminalExternal` checks `pending = 0`. The `p y` call makes the supplier
head selected, while `x a` makes the outer redex operand selected.

The module proves:

* `positive`: `M` has a positive source typing.
* `strictTarget` and `strict`: the unchanged whole `M` has a proper closed
  System F target, not merely a typing for the supplier or contractum.
* `operandSelected`: the exact operand class is selected in the literal graph.
* `link`: the literal graph has the requested one-way link from the redex
  head to the supplier head.
* `atMostTwo`: a finite `Label` annotation and `Q072CanonicalCut.conflictAtSites`
  cover every conflict head by the two actual sites `bindSite` and
  `supplierSite`.

The finite proof uses a separate `quiet` label for the inner `λz` binder.
Its only possible producer edge has a non-producer `p` head, so `Need` can
never reach `quiet`; this rules out the inner lambda as a third conflict.
Thus the checked subject has exactly the two-head cover needed by the
reconstruction hypotheses, while retaining a genuine captured external
terminal.

The direct and kernel checks for the new sibling are:

```text
cd formal
lake env lean Problem5/Work/Q091CapturedTwoHead.lean
lake build +Problem5.Work.Q091CapturedTwoHead
lake env leanchecker Problem5.Work.Q091CapturedTwoHead
```
