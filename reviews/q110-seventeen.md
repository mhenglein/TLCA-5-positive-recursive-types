# Independent review of the size-17 scan

The independent reader examined f59b62e, the two size exports, the scan
log and the miss list. No omission was found in the generator. When
a bare variable is the right child the left child must be an application.
Splitting it first preserves eligible operators and their order. An
operator lambda needs a body using its binder twice, so its minimum
size is four.

The reader confirmed both sets of counts, the ordered size-16 comparison,
odd-walk checks, size-17 digests and 56 distinct sorted miss indices.
The row recurrence is a consistency check. There is no separate size-17
reference list. The strict search tries only a bounded set of declarations
for lambda inputs. Successful searches still require proof checking and
failures cannot disprove typability. This review supports the [experimental
record](../research/work/Q110/seventeen/attempt.md) only.
