## Q066 result

Result: PASS for the normal-only control. Commit `e5a8b566283132a88c3f1290170446ea8c6fb831` on branch `codex/q066-normal-projection` adds `formal/Problem5/Work/Q066NormalProjection.lean` and `research/work/Q066/attempt.md`.

`closedNormalOperatorAccepts` constructs an Fω typing of `H (projection n)` for every closed beta-normal `H`, whenever `n` bounds `maxSpine H`. The same reserve scheme is assigned to every bound variable; all constructor kinds remain arbitrary. `projectionTyping` proves the input type, and `projectionNotPSystemF` proves `projection n` cannot have `pTy = forall X. X -> X` for `n >= 1` (hence for `n >= 2`).

Evidence: from `formal/`, `lake build Problem5.Work.Q066NormalProjection` completed successfully on Lean 4.33.1 (39 jobs). The result does not cover nonnormal operators, prove uniqueness of the input, or establish a separator.
