# Review of the twelve-node exclusions

The proof imports the raw positive typing judgment and transports any proposed derivation to the path semantics of Q038. I checked the two new cycle lemmas. Each supplies all the arrow equations on its walk, returns to its start, and traverses one input edge. The 101 individual proofs unpack the equations at the actual de Bruijn term and use arrow injectivity. The public theorem assumes only membership in the explicit list. Its conclusion quantifies over every valid context and result type. [Lean module](../formal/Problem5/Work/Q112NegativeTwelve.lean)

I reran the existing residual export from the two Lean functions. A separate Lean equality compares all 101 raw subjects, in order, with the proved list. The list has no repetitions. The check also counted 261 ordinary typings among the 362 residuals. Those counts alone would leave a coverage obligation for the full syntax. [Readback program](../research/work/Q112/coverage/check_twelve.py)
