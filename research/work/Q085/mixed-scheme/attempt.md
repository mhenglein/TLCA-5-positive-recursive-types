# Q085 mixed strict scheme

## Checked result

`formal/Problem5/Work/Q085MixedScheme.lean` now contains a kernel-checked
typing replay for a mixed function/body spine.

- `BeforePath` records the selected frame still ahead. Its indices are the
  number `q` of unmatched frames before that frame and the number `k` of
  waiting applications at the current node.
- `AfterPath` records the selected binder in the context. Its indices are the
  final pending count `P`, the remaining unmatched-frame count `q`, and the
  current waiting count `k`.
- `beforeType` types a `BeforePath` node at
  `prefixTy (q+k) (callerScheme D H)`.
- `afterType` types an `AfterPath` node at
  `prefixTy (D-P+k+q) r`, using the selected declaration
  `prefixTy D r` and `P ≤ D`.
- `mixedSchemeOfPath` specializes this to the exact Q085 target:

  ```text
  SystemF d e W
    (prefixTy j (callerScheme D (F-1-j + (D-P))))
  ```

  for a path with `F` total unmatched frames, selected-frame index `j`, and
  terminal pending count `P`.

The proof uses ordinary System F generalization at every unmatched lambda.
Applications replay one prefix slot with `popPrefix`. After the distinguished
lambda, the special declaration is `prefixTy D r`; a terminal variable can
either use it directly or open an ordinary `packageTy 0` declaration. The
`finiteSide` adapter records the exact zero-pending invocation of
`Q081FiniteArguments.synthesize` for arbitrary side arguments.

## Bridge at the first checkpoint

The graph-side worker must construct a `BeforePath` witness from:

1. `Q084SupplierSpine.selectedBinder`, which gives the unique selected frame
   and the terminal input equality;
2. `Q075Origin.pendingSelected` and `Q081InnerQuiet.quietInside`, which give
   selected function results and unselected supplied binders;
3. the raw `binding` recursion, which distinguishes a waiting lambda, an
   ordinary unmatched frame, and the distinguished frame; and
4. C101 finite synthesis, instantiated through `finiteSide`, for each argument
   child.

The bridge should recurse on the function child at an application with `k+1`,
on a matched lambda body with `k-1`, and on an ordinary unmatched lambda body
with `q-1`. At the marked lambda it switches to `AfterPath`; its equality
field must instantiate `H` with
`frames.length - 1 - j + (D-P)`. No beta expansion or target typing premise is
used by the checked replay.

## Validation

From `formal/`:

```text
lake build Problem5.Work.Q085MixedScheme
```

passed on the isolated branch. The source is intentionally unregistered and
does not modify shared indexes or ledgers.

## Bridge invariant

The indexed witness is not a phantom application stack. In the exact wrapper,
the initial state is `BeforePath ... q=j k=0 g=[] W ...`. Here `j` is the
selected frame index, while `H = F-1-j+(D-P)` is the caller codomain rank.

Before the selected frame, maintain `binding m k = .frame q` at each
function/body occurrence. An application moves to its function child with
`k+1` and keeps `q`; a lambda with `k>0` uses `lamMatched` and keeps `q`; at
`k=0` and `q>0`, `binding` reduces to `.frame (q-1)` in the body, so use
`lamFrame`. At `q=0`, the current lambda is the selected frame, its body has
`binding body 0 = .outside 0`, and `special` switches to `AfterPath`. The body
rank is `F-1-j`, since `H = (F-1-j) + (D-P)`.

After the selected binder, maintain `q = (frames k localLabels).length`.
Applications and matched lambdas preserve this length; an unmatched lambda
consumes one `lamFrame`; the terminal variable has `q=0`. `binding` and the
local `Laws` variable equation provide the final `g[i]? = some v` premise.

This removes an easy indexing mistake: `j` is the initial `q`, not the initial
`k`. The target `prefixTy j (callerScheme D H)` is exactly the `beforeType`
invariant `prefixTy (q+k) ...` at the root.

For the graph instantiation, derive selected result labels recursively from
the supplier `Laws`: an application function is selected by `Need.call`, and a
lambda body by `Need.result` from its selected result and arrow edge. Use
`quietInside` for every binder with positive pending count. For unmatched
frames, `selectedBinder` says the frame input is selected iff its frame index is
`j`; every `lamFrame` binder before or after the special frame is therefore
unselected. Side arguments use `finiteSide`; before the special frame use
`packageTy 0` as the proper tail, and after it use the `r` from `AfterEnv`.

The first design asked `SideAfter` for every D, including zero. An early suggestion was to call `closedInside` on each side argument. A side argument can refer to an enclosing parameter of W, so the suggestion fails on open occurrences. The final path carries D = nodes W and an actual proper result type r, types the argument under its true declarations, and discharges all graph obligations. [Exact construction and checks](../closed-original/attempt.md)
