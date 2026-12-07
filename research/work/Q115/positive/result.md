# Fourteen-node target typings

All 98 graph-positive subjects have strict System F derivations on their original syntax. This includes the 19 four-head rows and every other graph-positive row. The table is in the emitter’s original order. [Claim](../../../claims/C153.md)

At a visible application of a lambda, the search first typed its actual argument. It generalized type variables that were free in the argument type and absent from the surrounding context. It could then instantiate that declaration separately at each use. The proofs keep the original applications and lambdas. Some subjects need a polymorphic input on a lambda that is passed as a value. Trying the types of identity and the first projection handles these cases. A successful search result is retained as a System F certificate with explicit lambda domains, generalizations and instantiations. Lean validates those annotations from scratch. [Certificate data](../../../../formal/Problem5/Work/Q115Positive.lean)

Run `python3.12 -B research/work/Q115/positive/check.py` to reproduce the export comparison. The checker and table can also be replayed with `lake --dir formal env leanchecker Problem5.Work.Q115SystemFCert` and `lake --dir formal env leanchecker Problem5.Work.Q115Positive` after building the latter module.

Four particularly polymorphic rows have direct derivations at indices 66, 67, 96 and 97. Index 69 also has an independent derivation for an iterable polymorphic family. The common table check recomputes the 19 four-head indices and matches all five independent subjects to the raw export by definitional equality. [Direct derivations](../../../../formal/Problem5/Work/Q115Four.lean) · [Cross-check](../coverage/check_tables.py)
