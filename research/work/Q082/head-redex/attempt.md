# Selected suppliers with an inner head redex

The first proposal was to move a shared typing through an identity-wrapped supplier I U. On a linked two-head graph, this configuration would create another supplied selected lambda inside the outer operand.

For the common term λa.(λx.x a) W, the literal producer-only graph gives the following results. I is the identity and K is the first projection.

| W | Conflicting class IDs | Directed links | Source |
|---|---|---|---|
| (λz.I) K | 3, 4 | 3 → 4 | Simply typed |
| (λz h.h z) I | 3, 4 | 3 → 4 | Simply typed |
| (λz.z) I | 3, 4, 7 | 3 → 4 and 7 → 4 | Simply typed |

Run `python3.12 -E -B research/work/Q082/head-redex/controls.py` from the repository root. The controls reuse Q071's principal quotient. The expected class identities and link endpoints are checked in the script. They give three examples.

The unbounded [Lean proof](../../../../formal/Problem5/Work/Q082HeadRedex.lean) handles any inner redex whose body has its supplied variable at the head after zero or more leading lambdas. Replaying `lake build Problem5.Work.Q082HeadRedex` and `lake env leanchecker Problem5.Work.Q082HeadRedex` from `formal/` checks this independent of the enumerator. The theorem covers open interior arguments. Handling the first two rows uniformly for every surrounding client is a separate obligation. [C099](../../../claims/C099.md)
