# Q096 internal-head open operand

## Goal

Prove the original strict System F typing theorem for an arbitrary selected
operand `W` whose Q084 function/body terminal is an internal frame:

```lean
Q084SupplierSpine.binding W 0 = .frame j
```

The operand may capture surrounding binders. The theorem should instantiate
`Q094CapturedContext.originalOfInterface`; it must provide a `ShareableAt`
witness in the actual `RawScope` of each selected redex occurrence.

## Planned proof boundary

1. Build the Q084 local incidence laws at the selected occurrence `q` with
   `Q076Contraction.lawsAt` and a local label function.
2. Generalise Q084's private terminal argument to arbitrary `RawScope` depth.
   The explicit `.frame j` hypothesis removes the closed-term rejection of the
   `outside` case; the terminal frame still supplies the selected identity
   route.
3. Replay the frame through the local deterministic edge relation, producing a
   pruned `Q080DelayedTyping.Route` to the selected operand result.
4. Replay Q085's before/after path typing over the actual outer scope. Existing
   `BeforePath` and `AfterPath` already accept arbitrary graph and type contexts;
   only the syntax/occurrence extractor and side-argument synthesis need an
   open-scope adapter.
5. Turn `Captures` into `BeforeEnv`/`AfterEnv`: selected outer declarations are
   assigned `packageTy 0`, except the selected frame declaration, assigned the
   caller prefix. Use Q081 finite synthesis for every side argument.
6. Return the caller scheme and route to C117's `originalOfInterface`.

## Invariants

- `P = (finish 0 lab).2`, `D = nodes W`, and `F = (frames 0 lab).length`.
- The route index is the selected frame index `j`; its target is the operand
  result. The type rank is `H = F - 1 - j + (D - P)`.
- Every function/body node remains selected. Any unmatched frame other than
  `j` is unselected. A variable lookup is resolved against the actual whole-
  term scope, not an empty local scope.
- A side argument receives only a strict type from the current actual scope;
  its selected declarations are package types before the frame and package or
  the fixed prefix type after the frame.

## Expected residual gap

If a direct scope adapter cannot be proved without changing Q085's public
relations, keep the type replay unchanged and expose a Q096-specific extractor
whose `RawScope` premise is for the whole term at `follow (.arg q) p`. This
isolates the open-scope transport from the already checked Q085 induction.
