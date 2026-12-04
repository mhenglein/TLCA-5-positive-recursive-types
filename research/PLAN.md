# Proof routes

A positive answer needs one term with a positive typing and a proof excluding every Fω typing. A negative answer needs a transformation or existence proof for every positive derivation. Either route must use the same unannotated term on both sides. [Target and quantifiers](problem.md)

| Route | Independent starting questions | Evidence that advances the route |
|---|---|---|
| Adapt the known Fω obstruction | [Replace the self-application](questions/Q001.md), [extract the original obstruction](questions/Q005.md) | Derive a positive type for a named candidate. Identify exactly which premises of the Fω impossibility proof still hold. |
| Construct a uniform Fω typing | [Translate positive derivations](questions/Q002.md) | Treat a recursive hypothesis at multiple unfolding depths. Check that all uses of a bound term variable share one valid Fω assumption. |
| Exclude a family by semantics or kind constraints | [Find a necessary invariant](questions/Q003.md), [bound kinds for a family](questions/Q009.md) | Prove the invariant for the full rules, or prove the family-specific reduction before using bounded evidence. |
| Search recursive data examples | [Scott or Parigot eliminators](questions/Q011.md) | Type a literal consumer in the simple positive system. Rule out alternative Fω typings of the same term. |
| Certify positive witnesses | [Signed constraints](questions/Q004.md) | Reconstruct a derivation with valid types and only the two allowed recursive rules. |
| Check the formal model | [Fω correspondence](questions/Q006.md), [positive correspondence](questions/Q007.md), [open vs. closed subjects](questions/Q008.md), [Fω typing for 22K](questions/Q010.md) | Give explicit rule translations or a minimal mismatch. Read back proofs in ordinary notation. |

These are independent entry points into shared mathematical questions. Each issue has a narrow first result it can deliver on its own. Integration of a final solution requires the relevant pieces to agree on the term and the rules. In particular, Q001 and Q005 can run simultaneously using the published U. A worker who finds that a necessary source is unavailable should report the precise missing rule or lemma.

The first Q005 and Q002 passes are [integrated and reviewed](../reviews/first-parallel-pass.md). For the next parallel run, [Q012](questions/Q012.md) isolates a single fold at an application argument and [Q013](questions/Q013.md) tests the second shared operand type. A researcher pursuing Q001 can apply both results immediately: look for a positive derivation covered by [C001](claims/C001.md) and try to type the unchanged candidate at an explicit interface as in [C002](claims/C002.md). Either successful Fω typing retires that candidate.
