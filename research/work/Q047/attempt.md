# Attempt: exact finite-spine reuse criterion

Date / author / session: 2026-12-05 / Codex correspondence

The compact route was independently checked against the coordinator's
kernel-accepted `/tmp/tlca5-six-short-var.lean` derivation and adopted here;
the owned file keeps the same singleton transfer, Q026 matching, and normal
spine-count argument without importing Q043's semantic layer.

## Exact statement

The formal family is `spine n`, with

```lean
spine 0       = .all .star (.var 0)
spine (n + 1) = .all .star (.arr (.var 0) (spine n))
```

For every `d`, `g`, `x`, `i`, and `j`, and every lookup
`entry : g[x]? = some (spine i)`, the checked theorem is

```lean
HasType d g (.var x) (spine j) ↔ i = 0 ∨ i = j
```

## Proof route

1. `singleton` transfers any derivation of `.var x` with lookup `x` to the
   singleton context `[Uᵢ]` and subject `.var 0`.  Its five induction cases
   preserve all unrestricted `gen`, `inst`, and `conv` steps.
2. `tail` wraps a positive declaration in one lambda and applies Q026's public
   `manyArrow` theorem to the source telescope.  The shared witness's final
   endpoint is `Conv (Uᵢ) (Uⱼ)` after `spineSub`; `normalStarEq` and the
   `arrowSpine` count distinguish the indices.
3. For a positive source and positive target, instantiate the assumed target
   at `U₀`; `tail` gives `i = j`.  For target `U₀`, instantiate it at the arrow
   `U₀ → Uᵢ₊₁`; `tail` would give `i = i+1`, a contradiction.
4. The reverse direction uses the direct variable rule for `i = j`.  For
   `i = 0`, it instantiates the `U₀` declaration at `Uⱼ`, for any `d` and any
   surrounding `g`.

## Evidence

From `formal/`:

```sh
lake build Problem5.Work.Q047SpineVariable
```

This passes with Lean 4.33.1.  The module also checks
`spineVariableBottom` and `spineVariableRejectsPositiveDistinct` controls.

## What this establishes

One positive declaration `Uᵢ` cannot be reused at another rung.  A `U₀`
declaration is polymorphic enough to instantiate independently at every rung.
This applies even when the derivation is allowed arbitrary higher-kinded
intermediate constructor types and arbitrary ambient term/context entries.

## Limits and handoff

The integrated theorem uses the same `Q042SingleConsumer.spine` definition as Q046 and Q048. The theorem concerns the literal variable subject only.  It does not classify
terms whose syntax is not `.var x`, and it does not by itself prove the full
same-term translation or the central separation theorem.  Q048 can use it as
the exact obstruction for a single bound variable that must serve two distinct
positive spine sites.
