# Review of the twelve-node exclusions

The proof imports the raw positive typing judgment and transports any proposed derivation to the path semantics of Q038. I checked the two new cycle lemmas. Each supplies all the arrow equations on its walk, returns to its start, and traverses one input edge. The 101 individual proofs unpack the equations at the actual de Bruijn term and use arrow injectivity. The public theorem assumes only membership in the explicit list. Its conclusion quantifies over every valid context and result type. [Lean module](../formal/Problem5/Work/Q112NegativeTwelve.lean)

I reran the existing residual export from the two Lean functions. A separate Lean equality compares all 101 raw subjects, in order, with the proved list. The list has no repetitions. The check also counted 261 ordinary typings among the 362 residuals. Those counts alone would leave a coverage obligation for the full syntax. [Readback program](../research/work/Q112/coverage/check_twelve.py)

## Universal coverage at size twelve

The root pattern is a single hole of size twelve in an empty binder context. Its predicate requires actual syntactic closure and exact size. A hole of size n+2 either contains a lambda with a body of size n+1, or an application with positive operand sizes i+1 and n−i for 0 ≤ i < n. The scope grows by one only under a lambda. `expandCovers` and `branch` prove that this split preserves every matching term. `leaf` uses `memTermsAt` at each hole. The macro chooses batches using counts. The proof still checks if each split covers the input and if each leaf passes the predicate. [Syntax coverage](../formal/Problem5/Work/Q112Enumeration.lean)

The terminal predicate is exactly the disjunction of the existing certified check, the ordinary-type verifier and membership in the 101 negative cases. Positive typing rules out the third alternative. The least-size theorem reuses the previous attainment theorem and the same 24-node witness. The lower bound quantifies over every valid source context. Local builds and direct kernel replay passed. [Combined theorem](../formal/Problem5/Work/Q112SizeTwelve.lean)

## Capturing the outer variable at size 22

I checked the de Bruijn distances in the callback and both client calls. All four public facts use `capturedWitness`: closure, size, positive typing and the explicit Fω derivation. The quantified target type and empty contexts build through the standard typing judgment. The target conclusion therefore rules out this raw candidate. The dependent module built and passed `leanchecker`. [Candidate proof](../formal/Problem5/Work/Q112Shorter.lean)

## Reusing the inner binder

The context lookup in the inner call shifts the indices of both variables at each intervening lambda. Raw arrow injectivity identifies the outer input domain with the type of the inner argument. The resulting single input loop is impossible for the positive semantic values. The concrete term differs from the verified 24-node witness at precisely the inner argument and has 23 nodes. [Proof](../formal/Problem5/Work/Q114ReusedBinder.lean)

## Complete size-thirteen coverage

I read the four alternatives in the terminal predicate. Each of the first three supplies its target typing through an existing soundness theorem. The fourth requires membership in the explicit 731-term list. The root covers all closed thirteen-node terms. A zero-size hole and a size-one hole in an empty context are impossible by the original syntax. This shortcut also excludes an application with such a hole on either side. The other branches use the same exhaustive constructor proof as at size twelve. [Coverage theorem](../formal/Problem5/Work/Q112SizeThirteenCover.lean) · [Syntax proof](../formal/Problem5/Work/Q112Enumeration.lean)

The residual emitter recomputes the four positive-graph subjects and the 731 distinct negative-graph subjects from the existing Lean functions. It compares both lists in order with Lean definitional equality. The full raw syntax count is 580,466. Grouping the cover by syntax pattern reduced the local build's maximum resident memory from 6.2 GB to 2.7 GB. The previous hosted Lean check took 19 minutes out of a 20-minute limit. The expanded check has a 60-minute limit. [Emitter](../research/work/Q110/finite-typing/residual_graphs.py) · [Workflow](../.github/workflows/formal.yml)

## The fourteen-node lower bound

The certificate generator starts with the raw syntax equations. Every variable refers to its actual binder, every lambda determines an arrow and every application determines its operator’s arrow. Each merger keeps a Lean equality proof. When two arrow values are equal, `arrowInj` justifies the equality of their inputs and outputs. A Python graph search chooses a walk from the resulting classes. Lean checks each edge against the original equations, including the final return to the starting value. It checks odd parity by reduction. A graph label alone supplies none of these proofs. [Generator](../research/work/Q112/coverage/certify_thirteen.py) · [Generated certificates](../formal/Problem5/Work/Q112RawThirteen.lean)

I checked the generator against all 731 distinct raw terms. The proof pairs each term with its exclusion and uses definitional equality to match the precise ordered table in the size-thirteen cover. An independent derivation for row 574 reconstructs the six-edge walk from four named equations. Its more local two-edge contradiction agrees with the generated proof. [Independent proof](../research/work/Q112/thirteen/row574.lean)

The global theorem quantifies over every syntactically closed term and every valid positive context. It combines the complete size-thirteen result with the prior theorem through twelve. It preserves attainment of the minimum. The 24-node witness also directly refutes minimality of 28. [Combined theorem](../formal/Problem5/Work/Q112SizeThirteen.lean)
