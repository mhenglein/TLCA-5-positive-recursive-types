# Q119 mixed application and binder edits

The integrated proof now gives every one of the 342 graph-positive subjects an Fω typing. The sections below record the search checkpoints that produced the individual derivations. Each of the original 54 unresolved rows has an explicit target theorem in the `integrated_target` field of `status.json`. [Combined theorem](../../../../formal/Problem5/Work/Q119MixedResult.lean) · [Independent readback](../check_mixed.py)

Status: bounded target search; no new separator established.

## Scope and input

This branch starts at `dd7585ec6a2addea7b259110e1bdfcabbdd16972` on
`codex/q119-mixed-edits`. The durable `generate.py` script asks Lean to
serialize `Q110Identity.witness`, the checked 24-node source, and regenerates
the repeated application-deletion and binder-deletion/rebinding closure. It
then selects 12,985 distinct terms of sizes 15 through 23. The generated
export has SHA-256

```text
e2e86ce6549157894ea69ee8d878df305d18b1baa97fe357f02511374d4eff01
```

The independent signed producer graph classifier gives:

| graph result | count |
|---|---:|
| `positive_recursive` | 342 |
| `simple` | 941 |
| `negative_cycle` | 11,702 |

The 342 possible rows split by raw size as follows:

| nodes | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| graph-positive | 43 | 73 | 65 | 47 | 59 | 20 | 25 | 7 | 3 |

This graph classification is only a candidate filter. It is not by itself a
Lean positive-recursive typing proof.

## Target evidence

The inspected Q120 synthesizer was run over all 342 graph-positive rows. It
tries modes `0`, `1`, and the 64 binder-mask modes `2..65`, followed by the
single- and two-position identity/K/triple/bottom plans. It found 288 strict
Curry System F certificates:

```text
modes Counter({1: 114, 0: 82, 3: 35, 'poly': 32, 6: 22, 4: 3})
unresolved [46, 47, 51, 67, 88, 121, 122, 135, 136, 151, 158, 183, 184, 185, 188, 194, 198, 199, 228, 231, 232, 234, 239, 240, 243, 244, 263, 265, 266, 267, 269, 272, 287, 288, 289, 292, 293, 299, 300, 301, 308, 311, 312, 313, 314, 316, 328, 329, 332, 334, 336, 337, 339, 340]
```

The generated declarations are in
`formal/Problem5/Work/Q119MixedCandidates.lean`. The `strictIndices` list
records the original index among the 342 positive rows, and `strict` proves a
strict System F derivation for every corresponding raw subject. `typable`
embeds those derivations into the repository's Fω judgment. The module passes:

```text
cd formal && lake env lean Problem5/Work/Q119MixedCandidates.lean
```

The existing Q110 executable cover independently classifies 146 of the 342
rows as `covered` and leaves 196 as residual. Its sound theorem still
requires a positive source derivation, so this count is not an unconditional
target result for graph-positive rows.

## Additional checked target rows

Eleven Q120-unresolved rows already have direct target declarations in earlier
modules: rows 158, 265, 272, 299, 300, 301, 329, 336 and 337 are covered by
`Q116PruningPositive.typable`; row 340 by
`Q117RebindingPositive.typable`; and row 339 by
`Q117RebindingOmega.typable`.

Row 88 now has an independent strict System F certificate in the new module:

```text
λa.(λf.f (λx.a)) (λg.g (λh.g (g a)))
```

In de Bruijn syntax the exact raw subject is `row88Term`, and
`row88Strict : ∃ t, SystemF [] [] row88Term t` is kernel-checked. Its
certificate uses the two polymorphic binder schemes
`∀A.A→A` and `∀A B.A→B→B`; it is a strict F proof, not merely a graph result.

Consequently, the 54 rows left by the initial synthesizer have 12 checked
target resolutions before the additional direct certificates below (the eleven
earlier declarations plus row 88). All 54 exact rows are recorded in
`status.json`; after the additional four direct certificates and the row-334
bridge, 37 entries remain without a target declaration on this branch. Each
record has its positive-row index, node count, raw de Bruijn syntax, and no
claim stronger than `q120 = unresolved`.

## Coordinator reduction cross-check

The coordinator also replayed exact capture-avoiding β-reduction from all 342
graph-positive rows for at most five contractions. It reported 10,251 distinct
states, with new states by distance `342, 269, 369, 615, 1,642, 7,014`, and
no checked 24/25/28-node witness occurring as a raw subterm. This is only a
short reduction-route exclusion; it does not classify the residual rows.

## Additional direct target certificates

Five of the remaining rows now have independent strict System F target proofs
in `Q119MixedCandidates`:

| positive row | nodes | checked declaration |
|---:|---:|---|
| 88 | 16 | `row88Strict` |
| 228 | 19 | `row228Strict` |
| 263 | 19 | `row263Strict` |
| 269 | 19 | `row269Strict` |
| 328 | 21 | `row328Strict` |

The declarations replay explicit certificates with `infer ...` and
`inferSound`; they prove the exact raw de Bruijn subjects after erasure.  The
public `specialTerms`, `specialStrict` and `specialTypable` declarations give
one small aggregate for these five rows.  Row 334 is separately identified
with the existing checked theorem
`Q110OneGapTarget.shortWitnessOmega`; its exact syntax was compared against
the serialized row before adding that bridge to `status.json`.

The useful closed schemes behind the new certificates are the bottom-like
`O = forall X.X`, `P = O -> O`, and the continuation scheme
`K = forall X.(P -> X) -> X`.  Rows 228, 263 and 328 use explicit
instantiations of these schemes; this is why the bounded synthesizer did not
find them automatically.

## Limits and next question

No term in this branch is promoted as a separator. The 288 generated strict F
proofs, the eleven earlier target proofs, and the five direct certificates
rule out those candidate rows as separators regardless of their source status.
The residual graph-positive rows need either a source-positive derivation plus
a target obstruction, or a target typing. A bounded failed synthesis is not an
Fω untypability proof.

The coordinator's separate iteration and captured-callback files are still
needed to close the other rows from the initial 54-row residual.  This branch
does not claim that its bounded synthesis alone is complete.  The exact raw
terms and target declaration names are in `status.json`.

Reproduce the exact export and graph census from a fresh checkout with:

```text
python3 research/work/Q119/mixed-edits/generate.py \
  --output /tmp/q112-combined-large.json
python3 research/work/Q119/mixed-edits/census.py
```

The first command reproduces the recorded export hash byte-for-byte.  The
second command regenerates it in memory when no input path is supplied.  An
archived JSON export may still be passed as the first argument to `census.py`
for an exact replay.
