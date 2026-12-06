# Q096 result

## Checked result

`Problem5.Work.Q096InternalHead.original` proves:

```lean
theorem original (C : Context) {b W : Term} {j : Nat}
    (hbind : Q084SupplierSpine.binding W 0 = .frame j)
    (pos : Positive.HasType [] (C.fill (redex b W)) ty)
    (two : Q073Reduction.AtMostTwo (C.fill (redex b W)))
    (need : Selected _ (Q076Contraction.operand C b W)) :
    ∃ out, Proper [] out ∧
      SystemF [] [] (C.fill (redex b W)) out
```

This is the unchanged syntax theorem for arbitrary `C`, `b`, and `W`.  `W`
may capture surrounding binders.  The only operand-side condition is that the
Q084 terminal is an unmatched internal frame.

## Proof shape

- Q084 now exposes `quiet`, `positions`, and `terminalAt`; `terminalAt` accepts
  an arbitrary `InScope depth W` and a local quiet proof.
- `Q096InternalHead` replays Q085 `BeforePath`/`AfterPath` against actual whole-
  term `RawScope M (follow (.arg q) p) ss` scopes.
- Side arguments use `Q081FiniteArguments.synthesizeIn` with the actual outer
  environment.  The fixed synthesis budget is `D = nodes M`, which safely
  bounds pending arguments contributed by the surrounding syntax.  This is
  enough for the caller scheme; no closed-supplier assumption is used.
- Frame uniqueness comes from `Q084SupplierSpine.positions`, functional output,
  the selected terminal frame, and the two-head conflict cover.  The route is
  replayed with `use = Selected M`, after lifting `Call` laws pointwise.
- The result is passed to `Q094CapturedContext.originalOfInterface`.

## Open control

`openControl` is

```text
λp. (λz. p) (p y)
```

in de Bruijn syntax.  Lean checks `openControlInternal`:
`binding openControl 0 = .frame 0`, and `openControlNotClosed` proves it is
not `InScope 0`.  The theorem therefore covers a genuinely captured internal
terminal, not only a closed supplier.

## Validation

- `lake build Problem5.Work.Q096InternalHead`
- `lake build Problem5.Work.Q084SupplierSpine`
- `lake env leanchecker Problem5.Work.Q096InternalHead`
- `lake env leanchecker Problem5.Work.Q084SupplierSpine`
- `git diff --check`
- `python3.12 scripts/check.py` (36 tests passed; formal experiments not run)
- `python3.12 scripts/check_formal.py` (PASS; 1,457 audited declarations;
  kernel replay)

No `sorry` or new axiom is used by the Q096 proof.
