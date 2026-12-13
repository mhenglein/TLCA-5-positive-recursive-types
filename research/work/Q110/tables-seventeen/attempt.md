# Two exact tables at seventeen nodes

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7679189330).
Start at 985e548 with the local size-17 export from f59b62e.

Check the positive list against the export digest. For the strict System F
cases use C168's batches and verify the raw erasure. Match the remaining
subjects to the unary table. Prove by definitional equality that the
ordered partition of the full list gives those two lists, then use the
appropriate derivation on each side. For the negatives use the C160
template on fresh input and check the exact list and its length.
A table proves a claim only for its own members. No size bound follows.

## Reproduction

Use Python 3.12 and Lean 4.33.1. In a fresh checkout, reuse the
[bounded export](../seventeen/attempt.md). The commands below use the
same scratch `work` variable and two new output directories. They run
serially with one Lean worker, at most 1,200 seconds per generated
compilation or kernel replay. A timeout leaves the result unknown.

```sh
for side in target negative; do
  nice -n 16 python3.12 -B research/work/Q110/tables-seventeen/replay.py \
    "$side" "$work/out/size17.jsonl" "$work/$side" || exit 1
done
```

The runner preserves the two subject digests in the scan record.
It also checks size, scope, distinctness, verdicts and the combined
order. The SHA-256 of all compact JSON pairs [verdict,term] including
final newlines is
`3bbeb5b90de745e67137820cf2a8d06333d79d638e7c59a224d29f31d4aa559b`.
The initial runner at 220821b checked order only within each list.
After independent review, the strengthened reader returned identical
records in identical order for both lists. Controls rejected an open
term, a duplicate, an unknown verdict and a transposition. The proof
generators were unchanged. The digests identify the inputs. Lean
establishes the statements for the actual generated syntax.

## Target results

All 57 strict batches and the aggregate passed compilation and kernel
replay. Q110Unary, Q110UnaryTable and Q115SystemFCert passed separate
kernel replay. For 7,241 cases the strict certificates erase to the
raw subject lists by definitional equality. The remaining 56 cases
match the unary table. The aggregate Q110TargetSeventeen.partitionExact
compares both lists with the partition of the original ordered terms,
including their interleaving. The proof of typable uses either the
strict embedding or the direct unary theorem.

The aggregate partition and count proofs use no axioms. The remaining
three audited declarations classified, strict and typable use propext
and Quot.sound. Their transitive dependencies include the relevant
batch proofs. No separate axiom count per individual term is claimed.

## Source results

Q110NegativeSeventeen.excludedAll proves that each of the 27,206
listed terms lacks a positive recursive typing. The first 63 batches
contain 426 terms each and the last contains 368. The aggregate proves
the list equality and its length. All 65 generated modules and the
graph dependency passed kernel replay. The seven aggregate axiom
sets use only propext, Quot.sound and Classical.choice. The membership
lemma negativeIn_mem uses just propext and Quot.sound.

For a check on the generated files, update a SHA-256 successively
with each filename, a zero byte and its file bytes in numeric part
order followed by the aggregate. With the generator at 220821b the
results were

- target `4832a5a8bf891c86a6d9d64787f6a125de6269cf2dd443c321d01366fc9f40ae`
- source `5937ff767a3d6feb719f089d994768ac99b6661d7965018e76a96da6d92fab04`.

The full run used Lean 4.33.1 and Python 3.12.5. A fresh worktree
built its dependencies before the target batches. The negative run
used the same worktree. Both receipts and logs matched the expected
module names and axiom sets. The lists alone do not show that a
least separator of size 17 must reach one of them.
