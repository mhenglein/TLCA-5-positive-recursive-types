# Q095 external-frame collision

Date / author / session: 2026-12-06 / Codex Q095 frame-collision
Base: `383a6215b7eeb8e90657b59804709a763360b2d7`

## Exact target

Let `M = C[(λx.b) W]` be a closed positive term with at most two conflict
classes, where the selected operand `W` has an externally bound terminal on
its function/body spine.  A frame is an unmatched lambda on that spine: its
result is a producer head, its binder is the frame input, and no static
argument is pending at the site.  Decide whether two distinct frames can both
have selected inputs.

The bounded control in `research/work/Q095/frames/check_graphs.py` finds no
two-head example.  That computation is only a control; it cannot establish
the quantified result.

## Candidate proof route

1. Reuse the supplier-side `frames`/`pending` definitions and the outer-redex
   conflict exposed by `Q084SupplierSpine`.
2. Prove that each unmatched frame gives a `ConflictAt` when its input is
   selected.  Prove that the supplied outer redex head is a distinct class
   from every unmatched frame head using `Q077PendingSites.sameLambdaSite`.
3. Establish the remaining frame-head separation from the realized arrow
   equations, or show that equality would create a prohibited producer link or
   an odd source cycle.  The external terminal is the only missing premise in
   `Q084SupplierSpine.selectedBinder`, whose closed-terminal proof already
   gives this separation for an internally bound terminal.
4. If the separation fails, search for a complete raw witness and replay its
   positive source certificate and two-head graph in a new Lean file.  Do not
   treat a bounded search without a kernel certificate as a result.

## Required evidence

- A kernel-checked theorem with all quantifiers and the exact open-terminal
  scope, or a kernel-checked explicit positive two-head raw witness.
- An independent graph calculation used only as a sanity check.
- Focused Lean build, `git diff --check`, and repository checks where practical.

## Current status

The five-leaf control passes with 3,873 clients; 347 source-positive clients
select the supplier and every one has at least three conflict heads.  No
general result is claimed yet.

## Checked checkpoint

`formal/Problem5/Work/Q095FrameCollision.lean` now proves the exact graph
residual after a collision. `sameFrameArrow` uses producer determinism: two
selected frame conflicts with the same head have the same input and output.
`collisionInputAvoidsHeadsOfEqualHead` then proves that this common selected
input is not the frame head (otherwise `noSelfLink`) and is not the supplied
redex head (otherwise the two conflicts make reciprocal links, ruled out by
`Q075OriginTrees.noReciprocal`). `collisionInputNotConflict` proves that the
common input cannot itself be a third conflict under `AtMostTwo`.

This is not yet a full exclusion: it leaves the genuine residual where the
common input is selected but non-conflicting and distinct from both remaining
heads. A larger positive recursive control demonstrates why a blanket theorem
that all unmatched frame heads are distinct would be false: three nested frame
positions can share one class, but that term has four conflict classes. The
remaining proof must use the two-head bound to rule out exactly the non-conflict
input case, or supply a target typing for it.

## Route check for the remaining case

The neighboring Q100 `FrameRoute.Trace` result records a produced edge from
each frame head to the next frame head, including applications and matched
lambdas. Thus repeated equal frame heads give an output-side cycle. The replay
above makes this visible directly: every frame is `(head=1,input=3,body=1)`.
This is a legal positive recursive shape (`H = A → H`), so the route alone
cannot exclude the collision. It also explains why the next decisive step is
the multi-input strict-typing route from Q100, not another head-distinctness
lemma.
