# Review of the fourteen-node search

## The 98 graph-positive subjects

I traced the certificate checker through all five strict System F rules. Its generalization step shifts the term context beneath a new type variable. Instantiation substitutes a proper type, and application compares the complete domain type. The soundness theorem uses the existing strict judgment and its standard embedding into Curry Fω. At an empty input the derivations have empty kind and term contexts. [Checker](../formal/Problem5/Work/Q115SystemFCert.lean)

An independent program reran the original fourteen-node residual export and compared all 98 distinct erased subjects to the table by Lean definitional equality, in export order. The same 19 four-head indices occur in that list. These proofs settle whether those subjects can separate the systems. The rest of the syntax needs its own coverage argument. [List readback](../research/work/Q115/positive/check.py) · [Typings](../formal/Problem5/Work/Q115Positive.lean)

## The 4,897 source exclusions

The aggregate pairs each raw term with a proof that it has no positive typing in any valid context. I checked the actual projection from those pairs to the exported subject list and the conversion from list membership to the exclusion. The individual proofs use raw equations, equality transport and the checked odd-cycle theorem. A separate Lean program compares the ordered negative and positive tables to a fresh residual export. The shared proof checker replays all sixteen negative modules, including their private proof bodies. [Source theorem](../formal/Problem5/Work/Q115NegativeFourteen.lean) · [Independent table check](../research/work/Q115/coverage/check_tables.py)

## Independent target derivations and syntax coverage

The direct proofs use type assignment for identity and the first projection, with no call to the 98-row certificate checker. We checked their five raw subjects against rows 66, 67, 69, 96 and 97. The comparison also recomputes the four-head subset from the least producer-deterministic quotient. [Independent derivations](../formal/Problem5/Work/Q115Four.lean) · [Comparison](../research/work/Q115/coverage/check_tables.py)

An induction on unlabelled term shapes covers every exact-size shape. A second induction covers every in-scope choice of a variable for each leaf. Uninhabited shapes can be skipped. For any shape whose possible inference results exclude failure, every closed assignment has a target derivation. The size-14 buckets follow the leading lambdas and the size of the first operator. Thirteen lambdas followed by one variable form a separate case. [Shape typing](../formal/Problem5/Work/Q115ShapeTyping.lean) · [Coverage proof](../formal/Problem5/Work/Q115ShapeCover.lean)

The final coverage uses all twelve possible leading-lambda counts before an application and all thirteen possible operator-size buckets. Each chunk is a separate kernel decision. A length proof and a concatenation theorem join the chunks. If a negative lookup succeeds, equality with its pivot identifies an actual excluded subject. The final implication quantifies over every valid source context. The 24-node witness supplies the upper bound in the least-size theorem. [Global theorem](../formal/Problem5/Work/Q115SizeFourteen.lean) · [Lookup](../formal/Problem5/Work/Q115NegativeFast.lean) · [24-node theorem](../formal/Problem5/Work/Q110Identity.lean)

## Shorter callback and variable seeds

We checked the exact 21-node term and its subterm extraction proof. The callback equates its function input with the full arrow. For the two 23-node replacements, one term contains a literal self-call and the other forces the same forbidden loop through its typed application equations. The earlier proof covers the third variable choice. [Source derivations](../formal/Problem5/Work/Q115Sub24Candidate.lean) · [Earlier case](../research/claims/C151.md)
