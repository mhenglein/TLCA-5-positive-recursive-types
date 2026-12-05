# Sharp rank for K

For a proper Fω type A, normalize its type constructor and count the arrows on its output path, skipping universal quantifiers. This is the exact maximum number of leading lambdas in a term that can receive A. The maximum ranges over term contexts. A single free variable of type ∀X.X suffices to attain it, even when A has no closed inhabitant. At an arrow, introduce the argument and recurse on the output. At a universal, generalize the same term under a fresh kind variable. At a terminal type, specialize the one free variable.

When the same K has typings along a chain from A to B, each application adds a literal lambda. The sharp bound gives rank(A)+n≤rank(B) for n edges. Consequently, if one variable declared at Y has even one arrow instance A→B with rank(B)≤rank(A), K cannot have type Y. If a closed positive stream consumer has such a failure at every target input, its application to K is a separator.

The domain Y=∀X.(P→X)→X with P=∀X.X→X shows that this test reaches past cycles. The literal λf.f I inhabits Y. Every arrow instance of a variable declared at Y lowers rank by exactly one, so none of its nonempty paths can return to its start. Inversion uses one shared constructor witness for both endpoints.

A second inhabited domain, P→P→P→P→P, shows the limit of rank alone. Its arrow instances all grow. Nevertheless K cannot inhabit the domain. After two lambda inversions a variable at P would have to map P to P→P. Those endpoints have different normal forms.

The key proofs are `rankAttained`, `chainBudget`, `cycleHasFailure`, `separatorOfRank`, `Control.peelDecreases` and `Control.growingNoFailure`. Run `lake build Problem5.Work.Q056KRank` and `lake env leanchecker Problem5.Work.Q056KRank` from `formal/`. [Proof and both typed controls](../../../formal/Problem5/Work/Q056KRank.lean) · [Open consumer construction](../../questions/Q050.md)
