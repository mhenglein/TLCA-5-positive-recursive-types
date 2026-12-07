# Review of the twelve-node exclusions

The proof imports the raw positive typing judgment and transports any proposed derivation to the path semantics of Q038. I checked the two new cycle lemmas. Each supplies all the arrow equations on its walk, returns to its start, and traverses one input edge. The 101 individual proofs unpack the equations at the actual de Bruijn term and use arrow injectivity. The public theorem assumes only membership in the explicit list. Its conclusion quantifies over every valid context and result type. [Lean module](../formal/Problem5/Work/Q112NegativeTwelve.lean)

I reran the existing residual export from the two Lean functions. A separate Lean equality compares all 101 raw subjects, in order, with the proved list. The list has no repetitions. The check also counted 261 ordinary typings among the 362 residuals. Those counts alone would leave a coverage obligation for the full syntax. [Readback program](../research/work/Q112/coverage/check_twelve.py)

## Universal coverage at size twelve

The root pattern is a single hole of size twelve in an empty binder context. Its predicate requires actual syntactic closure and exact size. A hole of size n+2 either contains a lambda with a body of size n+1, or an application with positive operand sizes i+1 and n−i for 0 ≤ i < n. The scope grows by one only under a lambda. `expandCovers` and `branch` prove that this split preserves every matching term. `leaf` uses `memTermsAt` at each hole. The macro chooses batches using counts. The proof still checks if each split covers the input and if each leaf passes the predicate. [Syntax coverage](../formal/Problem5/Work/Q112Enumeration.lean)

The terminal predicate is exactly the disjunction of the existing certified check, the ordinary-type verifier and membership in the 101 negative cases. Positive typing rules out the third alternative. The least-size theorem reuses the previous attainment theorem and the same 24-node witness. The lower bound quantifies over every valid source context. Local builds and direct kernel replay passed. [Combined theorem](../formal/Problem5/Work/Q112SizeTwelve.lean)
