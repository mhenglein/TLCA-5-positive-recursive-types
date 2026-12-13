# Independent review of the literal family

At 8b33837 the reader compared the four exact patterns with the original
grammar and inspected the proof of coverage. The two markers must be
the actual outer binders. The inner reference to g under the one-gap
lambda advances by one. The r in a peel must have index zero. Closure
and the bounds on the three sizes give exactly the required ranges.
The proof permits nesting, overlap and arbitrary intervening binders.

The reader checked the subject list comparison and the transfer of
negative certificates through the final theorem. A preliminary Lean
test confirmed the equality of the ordered subject lists. The full
negative replay remained pending at this reading.

The reader noted that Lake can reuse prior builds and that the initial
runner printed a digest without checking it. The reproduction instructions
now specify a fresh checkout. The runner also pins the ordered list and
retains the original count check. The original census did not prescribe
an order. The exact Lean comparison remains essential.

## Final checks

The final clean replay at 8b510ad checked all four batches and the
combined theorem. All seven axiom sets matched. The declaration
readback confirmed that `exactList` compares the generated family
itself with the list in the certificate modules. The upper witness
is Q110Identity.witness and the lower bound assumes only family
membership and positive typability. [Evidence](../research/work/Q111/attempt.md)
