# Exhaustive classification by a checked test

[C185](../../claims/C185.md) · [Source comparison](names.md) ·
[Independent review](../../../reviews/q120-coverage.md)

## What is proved and what was evaluated

[Q120Coverage.reduction](../../../formal/Problem5/Work/Q120Coverage.lean)
takes the lower bound of [C180](../../claims/C180.md) as a parameter.
For every closed separator of size 18 it proves membership in some
`bucket k i` with k ≤ 10 and i ≤ 15. This includes applications at
the root. No leading lambda, seed, or callback is assumed.

[Q120Check.classification](../../../formal/Problem5/Work/Q120Check.lean)
takes the same bound, arbitrary lists of evidence, and the equality
`sweep e = true`. Its conclusion classifies **every** closed 18-node
term in both directions. The theorem is kernel-checked. The run below
evaluated its Boolean premise with Lean's executable evaluator. It did
not prove that equality in the kernel.

There is also a kernel proof about the literal table of 30,985 terms.
The independent census compares the complete set of these terms in
two orders. This comparison does not by itself prove coverage.
Absence of an odd walk is never used to infer a positive typing.

## Repeating the checks

Use the pinned Lean 4.33.1 (commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Python 3.13.13 and
C++17 (tested with Apple clang 21.0.0). The runs are deterministic,
with one job at a time. Run from the repository root. The scans reuse
the code at `5e630d3cceac914ec893e0c6ef82e2e88e24dc7f`. The direct
proofs are from `faef4e46740509033286bf9c54909f809359f51e`.

```sh
set -eu
export LEAN_NUM_THREADS=1
dir=research/work/Q120
out=$(mktemp -d)
nice -n 16 python3 -B "$dir/audit.py"
(
  cd formal
  for n in 17 18; do
    nice -n 16 lake env lean --run ../research/work/Q110/eighteen/scan.lean "$n" > "$out/raw$n"
  done
)
nice -n 16 python3 -B "$dir/prepare.py" "$out/raw18" "$out/evidence"
(
  cd formal
  nice -n 16 lake env lean --run "../$dir/run.lean" "$out/evidence"
)
nice -n 16 python3 -B "$dir/controls.py" "$out/evidence" "$out/corrupt"
nice -n 16 clang++ -std=c++17 -Wall -Wextra -Werror -O2 "$dir/independent.cpp" -o "$out/census"
for n in 17 18; do
  nice -n 16 "$out/census" "$n" > "$out/other$n"
  nice -n 16 python3 -B "$dir/compare.py" "$n" "$out/raw$n" "$out/other$n"
done
nice -n 16 python3 -B "$dir/targets.py" "$out/raw18" "$out/other18" "$out/typed"
```

The [audit](audit.py) runs Lake, leanchecker on 16 general modules,
the [kernel controls](controls.lean), declaration readback and exact
axiom-set comparisons on 42 declarations. It covers the direct proofs
and the helpers for the separate finite replay. It does not run
the generated tables. All 16 modules and 42 declarations passed.
No dependency beyond propext, Classical.choice and Quot.sound was found.

### Evaluation with the old search as a supplier of evidence

The [previous scan](../Q110/eighteen/scan.lean) emits residuals in
descending prefix length, then increasing left size, with row totals.
[prepare.py](prepare.py) checks the ordered digest of graph verdicts
and terms at 18 against the [previous record](../Q110/eighteen/attempt.md).
[compare.py](compare.py) checks both sizes. Both digests matched.
Among 3,648,156 size-18
terms reaching the individual typing tests, 3,447,884 passed the
finite test and a further 54,491 the ordinary test.

The supplier gives evidence for the remaining 145,781 terms, preserving
order within a split. [run.lean](run.lean) reads only the evidence.
The traversal in `sweep` generates the terms itself. Both lists must
end together at every split. An empty split still has a check.

* N gives input (0) and output (1) directions. [Q120Negative](../../../formal/Problem5/Work/Q120Negative.lean)
  builds and merges arrow equations and checks for a closed walk with
  these directions and odd input parity. There were 114,796 passes.
* S gives a strict System F derivation. The checker compares the
  erasure and infers the type in the empty environment. There were
  30,699 passes.
* U triggers reconstruction of a unary derivation. Success implies
  the [typing rules](../../../formal/Problem5/Work/Q110Unary.lean)
  derive the role. There were 261 passes.
* D checks membership in the exact [25-subject list](../Q110/residual18/subjects.jsonl)
  proved in [C184](../../claims/C184.md). The direct subjects from the
  scan also agreed byte for byte with that list.

The full evaluation returned `PASS Q120Check.sweep` for all 176 splits.
The intact (6,6) control passed with 18 cases. [controls.py](controls.py)
then verified rejection of seven changes. Omission and insertion failed
the length check. A certificate for another term, a false one-edge
cycle, an even walk and a spurious D failed at the altered position.
A trailing token failed to parse. The controls in Lean also test
incorrect merges, missing edges and wrong start sites for the separate
`Q120Hints.cycle` checker. Soundness rules out every such exclusion
of W or V.

### Independent enumeration

[independent.cpp](independent.cpp) generates words of length n on
variable, lambda and application. Start with one available slot.
The three letters change this count by −1, 0 and 1. Stop when the
slots are exhausted or outnumber the positions left. A word with
exactly zero slots at the end describes a unique ordered tree.
Record absolute binder positions in scope at each leaf. The product
of the list lengths counts all closed fillings of that shape.

Discard projections. Disallow a variable operator on the surface
and a redex with a variable argument anywhere. Enumerate every
choice from the binder lists. Check the uses of redex binders, the
local demand conditions and the literal I and K restrictions. Omit
the repeated-head and uniform depth tests. This deliberately visits
many more terms than the Lean scan.

For a finite typing encode bottom (∀X.X), I, K, the first projection
on three arguments, constant functions and arrows from bottom by a
stack. At a redex type the body with the type of the argument as the
binder's declaration. Otherwise apply the scheme of the operator.
For the remaining terms create arrow equations using the binder site
for each occurrence. Merge equal heads by recursively joining their
children. Starting with the direct input and output edges, propagate
both path parities as bit sets until stable or an odd loop is found.
Acyclic equations give simple types. Emit every remaining term,
encoding variables by de Bruijn index.

| Stage | 17 nodes | 18 nodes |
|---|---:|---:|
| Shapes, including those with no closed filling | 853,467 | 2,356,779 |
| Closed terms | 283,346,273 | 1,413,449,148 |
| After root and shape tests | 44,263,773 | 208,188,302 |
| After term tests | 2,360,317 | 10,830,611 |
| Finite typing | 1,977,375 | 9,077,210 |
| Acyclic graph | 10,272 | 54,491 |
| Odd loop | 366,166 | 1,667,925 |
| **Remaining** | **6,504** | **30,985** |

[compare.py](compare.py) checks the first three totals separately by
recursion. With d available binders, T(1,d) = d and T(n,d) for n > 1
is T(n−1,d+1) plus the sum of T(i,d) T(n−1−i,d) over positive child
sizes. Use 1 in the base case to count shapes. For the third line
keep separate counts by root and track whether a local lambda has
been crossed. Decode the output, reject unbound or repeated terms
and compare sets after the graph tests. **Both sets matched exactly**,
including all 25 direct cases at 18.

An early comparison missed 124 terms at 17 and 629 at 18. It treated
a lambda over a captured variable as a projection based only on
length. Both uses of that shortcut now check the actual binder.
The corrected program also checks output completion.

### Kernel proof of the common table

[targets.py](targets.py) requires the set comparison and the ordered
digest at 18. Groups of up to 96 terms and their certificates are
checked by `solveTargets` with an explicit list equality and
`decide +kernel`. Five groups fit in one module. Balanced concatenation
combines the lists and proofs into `Q120Targets.solved`. The 65 parts
and their aggregate all passed compilation and leanchecker. The
per-process timeout is 900 seconds. The theorem `count` uses no axioms,
`solved` uses propext and Quot.sound, and `exactCases` additionally uses
Classical.choice. The last theorem assumes actual table membership.
A pilot failed to locate compiled imports. The runner now isolates a
copy of the built library and puts the pinned compiler directory
first for compilation and replay.

## SHA-256 controls

| Bytes | Digest |
|---|---|
| Raw scan including totals, 17 | `afc69cd23be49cfe64d9398c3991910a51660d258012e082012862481bf82532` |
| Raw scan including totals, 18 | `70580a35e767c6dd0626a85ed9a8062a40d640f166478207ffd48cfc6e59a34c` |
| Evidence files at 18, numeric (k,i) order | `84e5fb508408fad675a95ed7ff374b6e4d3f7cec07cbe4e51f44f6212a52ed06` |
| Independent prefix words, 17 | `1799b9db2d5dbac1dbec09664dcfa570ba7152bd7e16755aa5b26fee529c565d` |
| Independent prefix words, 18 | `8ff9574c28b03892b86b49d7dda089b5d88697999cf5b65ed546cd75b1b13402` |
| Common terms in Lean scan order, 17 | `ac2bb8fd035d57cbf5c31adf6e0ee80ede22916f709e49e6e94eaef5d74f6e00` |
| Common terms in Lean scan order, 18 | `03e2d4aa3032705e585dd81cb6f997c45162d842d90f50aa7f0522c675b89806` |
| 66 Lean sources in generation order | `4900717f09b1e07e7c34f008ccdc33540cf70ccfe4c9ab88b3af7258498da898` |

Each common term uses compact JSON followed by a newline. For file
collections concatenate the file name, one zero byte and the file
contents for each file in the specified order. The checks refer to
UTF-8 files with LF line endings.
