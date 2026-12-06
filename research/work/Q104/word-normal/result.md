# Q104: arbitrary ordinary words reduce to a canonical open action

2026-12-06 · operational obligation for issue #106 · branch `codex/q104-word-normal`

## Result

`formal/Problem5/Work/Q104WordNormal.lean` proves the following unconditional
operational statement.

```lean
theorem wordNormal (typed : SimplyTyped [] w wordTy) (a x : Term) :
    ∃ u v, Steps
      (.app (.app (supplied w) a) x)
      (nest v (applyMany x a u))
```

Here `wordTy` is the ordinary type
`(o → o) → (o → o) → o → o`, `supplied w` is
`λa. (w K) (λr. r a)`, `Steps` is finite full raw β-reduction, and
`nest v (applyMany x a u)` is the capture-avoiding de Bruijn form of
`λ^v.(x a^u)`. No η-conversion is used.

The theorem applies to every closed ordinary `w`; `a` and `x` are arbitrary
raw terms. It therefore covers arbitrary higher-order redexes, duplication,
and erasure inside the ordinary word, subject only to the stated closed
simple typing derivation.

## Proof idea

The relation `Related a x ty m` fixes the seed `x` at the ground type:

```lean
| .atom _, m => ∃ u v, Steps m (action a x u v)
| .arr p q, m => ∀ n, Related a x p n → Related a x q (.app m n)
```

The fundamental theorem transports a `SimplyTyped` derivation through raw
substitution. Its lambda case uses the literal β-root step and the checked
substitution/lifting composition lemmas. The relation is backward closed under
every β-step and under finite `Steps`.

`K` adds one leading lambda to an action. `λr.r a` has two cases: on an
action with no leading lambda it appends one more `a`; on an action with a
leading lambda it consumes that lambda. This is why the result has some
natural pair `(u,v)` without requiring a normal-order strategy.

The outer supplier step is replayed separately. Since `w` is closed, the
substitution under `λa` is identity on `w` and `K`, and changes `peel` to the
capture-avoiding `peelAt a`.

## Controls

The module also checks two independently reusable ordinary controls:

```lean
def Wzero : Term := λp l x. x
def Werase : Term := λp l x. (λz. x) (p (l x))

theorem controlZero : SimplyTyped [] Wzero wordTy ∧ ...
theorem controlErase : SimplyTyped [] Werase wordTy ∧ ...
```

Each control invokes `wordNormal` for arbitrary `a` and `x`; they are not
claims about a target System Fω type.

## Verification

From `formal/`:

```text
lake build Problem5.Work.Q104WordNormal        PASS
lake env leanchecker Problem5.Work.Q104WordNormal  PASS
```

The module contains no `sorry`, `admit`, or axiom declaration. Direct Lean
readback reports the imported-project axioms
`[propext, Classical.choice, Quot.sound]` for `wordNormal`; no `sorryAx` is
present. The repository axiom inventory is owned by the integrator, so this
scoped branch does not edit `formal/audit.json`. `python3 scripts/check_formal.py`
also passed for the full audited repository (`1589` declarations). The wrapper
`python3 scripts/check.py` was attempted but is unavailable in this checkout's
Python 3.9.6; it requires Python 3.11 or newer.

## Uniform counts and target typing

The coordinator strengthened the operational result to `uniformAction`. One pair (u,v) works for every a and x. This follows by substituting the actual arguments in a reduction on two fresh variables. In the combined result every actual rigid-tail typing lies on the same diagonal, and existence of any such typing gives a least cutoff. The outstanding question is whether all ordinary clients have one. [Combined proof](../../../../formal/Problem5/Work/Q104WordSpectrum.lean)
