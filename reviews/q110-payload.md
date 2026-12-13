# Review of the fixed callback and variable argument

The independent reviewer traced the scope hypothesis through the outer
lambda, application, f binding, f call, r binding and r call. It yields
exactly depth three at the payload. There is no normality, occurrence,
identity or second-call restriction. The syntax outside V costs 18 nodes.
A sub-24 term has payload size 0 through 5, with no terms at size zero.

The reviewer compared the Python order with Q110FiniteTyping.termsAt.
The Lean proof checks the full list by definitional equality, then uses
memTermsAt to include any eligible term. The source generator must prove
each contradiction from raw equations. The target generator supplies
certificates whose erased terms are checked against the payloads.
The upper bound uses the literal Q110Identity witness.

The first audit incorrectly expected three axioms for the count. The
final audit checks no axioms for count, propext for uniform, and propext,
Classical.choice and Quot.sound for shorter and minimum. The combined
module passed independent Lean kernel replay. The type search is a way
to find evidence for finitely many terms. It does not decide Fω typing.

[Statement](../research/claims/C164.md) · [Reproduction](../research/work/Q110/payload/attempt.md)
