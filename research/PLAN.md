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

The [first pass](../reviews/first-parallel-pass.md) and [second pass](../reviews/second-parallel-pass.md) give a common starting point. [C003](claims/C003.md) requires both recursive rules below the first application of any separator. [C004](claims/C004.md) excludes the second shared domain for D and shows why the two operand calls must be studied together with the actual implementation. [C005](claims/C005.md) supplies the literal 22K control and all its two-numeral relatives. [C006](claims/C006.md) identifies a shared fixed-domain case and the exact assumption it uses. [C007](claims/C007.md) gives a one-fold derivation for which every finite layout fails and a polymorphic typing succeeds. [C008](claims/C008.md) uses the typing of D itself to exclude all arrow-headed inputs and two quantified input classes. The [current state](../STATE.md) assigns each next question to an existing issue.
