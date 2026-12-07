# Size-fifteen candidate review

The ordered input to the certificate checker is the erasure of its own annotations. A replay against the separately generated raw terms checks literal equality of all 642 entries in Lean. The proof exposes a strict System F derivation in empty contexts. It then uses the established embedding into Fω. The table check covered every graph-positive term in the recorded census and no graph-negative case. [Typing theorem](../formal/Problem5/Work/Q118Positive.lean) · [Readback](../research/work/Q118/check_positive.py)

The scan partitions by leading lambdas and first operator size. At size fourteen it returns exactly the same ordered JSON records as the previous full-list generator. At size fifteen a separate recurrence agrees on the total term count. The proof of a universal size-fifteen bound is still open. [Counts and hashes](../research/work/Q118/census.md)

The negative-side review checked the canonical JSON-record hash, all 27,724 distinct raw subjects and their order. An independent pass of Lean 4.33.1’s `leanchecker` succeeded on each of the 64 compiled parts and the aggregate. The aggregate exclusion and raw-table identity use only `propext`, `Classical.choice` and `Quot.sound`. [Proof generator and replay](../research/work/Q118/negative-replay/README.md)
