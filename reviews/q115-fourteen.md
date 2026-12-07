# Review of the fourteen-node search

## The 98 graph-positive subjects

I traced the certificate checker through all five strict System F rules. Its generalization step shifts the term context beneath a new type variable. Instantiation substitutes a proper type, and application compares the complete domain type. The soundness theorem uses the existing strict judgment and its standard embedding into Curry Fω. At an empty input the derivations have empty kind and term contexts. [Checker](../formal/Problem5/Work/Q115SystemFCert.lean)

An independent program reran the original fourteen-node residual export and compared all 98 distinct erased subjects to the table by Lean definitional equality, in export order. The same 19 four-head indices occur in that list. These proofs settle whether those subjects can separate the systems. The rest of the syntax needs its own coverage argument. [List readback](../research/work/Q115/positive/check.py) · [Typings](../formal/Problem5/Work/Q115Positive.lean)
