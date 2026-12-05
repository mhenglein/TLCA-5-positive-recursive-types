# Q062 spine replay

## Checked result

`formal/Problem5/Work/Q062SpineReplay.lean` proves the strict System F
replay lemma needed by the full one-conflict induction.

The public interface is:

```lean
def apps : Term → List Term → Term

theorem liftGen (h : SystemF d e m t) :
  SystemF (.star :: d) (e.map (Ty.rename Nat.succ)) m (t.rename Nat.succ)

theorem spineReplay
  (h : SystemF d (a :: g)
    (apps b (us.map (renameTerm Nat.succ))) t)
  (hu : SystemF d g u a) (pa : Proper d a) :
  SystemF d g (apps (.app (.lam b) u) us) t
```

`apps` is left-associated. Thus the input is
`(((b (rename u₁)) (rename u₂)) ...)`, and the output is
`(((λb.u) u₁) u₂) ...`.

## What is proved

The proof works by reverse induction on the pending operand list.

* At the empty spine, it constructs `((λ b) u)` with `SystemF.lam` and
  `SystemF.app`.
* At a non-empty spine, it exposes the final application and inverts the
  application derivation. The function prefix is replayed by the induction
  hypothesis. The final shifted operand is renamed back with `undoRen`.
* `undoRen` is a strict-System-F derivation induction. It traverses arbitrary
  `gen` and `inst` rules, so the argument is not assumed to sit in a
  monomorphic arrow telescope.
* The final-application helper uses an explicit `SystemF.rec` motive. Its
  `gen` case applies `liftGen` to the actual argument and recursively replays
  the same raw pending operand. Its `inst` case re-applies the instantiation.
* `liftGen` is proved by a generalized kind-context weakening lemma. The
  renaming under a nested universal uses `upRen`; the required composition is
  checked by `Q006Confluence.tyRR` and `instRename`.

The target type `t` is arbitrary at every call. No fixed package rank is
chosen across the spine, and each application obtains its own domain type
from the checked application premise.

## Checked command

From the `formal` directory:

```text
lake build Problem5.Work.Q062SpineReplay
```

This completed successfully on the Q062 worker branch.

## Handoff and limits

This is an independent kernel lemma, not the complete #67 theorem. The full
proof still has to provide the one selected producer's source derivation in
the exact `a :: g`/shifted-spine shape, and must connect its per-occurrence
package choices to the positive graph argument. The lemma also takes
`pa : Proper d a` explicitly, which is the well-formedness premise required by
the strict `SystemF.lam` rule.

The result is intended for the Q062 layered-typing worker. That worker can
apply `spineReplay` to an actual shifted body and retain arbitrary
quantifier introduction and instantiation steps between applications.
