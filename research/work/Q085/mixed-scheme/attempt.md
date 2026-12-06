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

## Remaining bridge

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
