# Q081 quiet-body synthesis

## Result

`formal/Problem5/Work/Q081QuietBody.lean` contains an independent,
kernel-checked synthesis engine for arbitrary arguments in a selected
head-normal supplier.

The main theorem is `Problem5.Work.Q081QuietBody.synthAt`.  For an occurrence
`p : Occ M m`, it takes:

* `RawBounded 0 M`;
* global quietness for every supplied lambda (`0 < pending q` implies that
  its binder is not selected);
* a finite bound `pending q ≤ D`;
* `Proper d R` for the distinguished result type;
* a `RawScope M p ss` and a `QuietContext M ss d g D R`;
* a pending type stack `args`, its length equation, and properness of each
  supplied argument type.

It returns a type `t` with `Proper d t`, a strict `SystemF` derivation for
`m` under `g`, and an explicit `ConsumeTy R t args out` witness.

`QuietContext` is the integration boundary.  Each scope entry has a proper
type.  If its literal site is selected, the type is either `bottom` or
`prefixTy D R`; unselected entries can retain any proper type.  A supplied
lambda extends the context with the exact input type of the pending stack,
using quietness to discharge the selected-site implication.  An unsupplied
lambda extends it with `bottom`.

The type-level process is explicit:

* ordinary arrows consume their exact domain;
* `bottom` consumes any proper type and remains `bottom`;
* `prefixTy (n+1) R` consumes any proper type and becomes
  `prefixTy n R`.

The variable case derives selection from `pendingSelected` and the raw
scope/binder equality.  Therefore no graph path or source label must be
carried in the pending stack.

## Scope and limits

This module deliberately proves the synthesis lemma, not the enclosing
head-normal client theorem.  A caller still has to provide the finite
pending bound, lift local quietness to the chosen supplier, and construct the
`QuietContext` for its leading formals.  `synthClosed` is the empty-context
corollary.

The quietness assumption is global over `M`.  For the remaining #83 route,
the coordinator can instantiate `M` with the selected supplier body `W` and
use the inner-quietness result to establish this premise.  This avoids
incorrectly treating a selected outer lambda as a quiet site.

## Verification

From `formal/` on branch `codex/q081-quiet-body`:

```text
lake env lean Problem5/Work/Q081QuietBody.lean
lake build Problem5.Work.Q081QuietBody
lake env leanchecker Problem5.Work.Q081QuietBody
```

All three checks passed on Lean 4.33.1.  The module imports only existing
repository modules and contains no axioms or unchecked computational search.

## Handoff

The coordinator may use `QuietContext`, `ConsumeTy`, `stepTyping`,
`stepProper`, and `synthAt` as a separate checked synthesis implementation.
The implementation is intentionally independent of `Q081InnerQuiet` and of
the whole-term client wrapper; those results only need to instantiate its
quietness and context premises.
