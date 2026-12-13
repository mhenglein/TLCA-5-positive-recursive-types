# Review of size-15 coverage

## First independent reading, 13 December 2026

The reviewer checked the bound on repeated bottom arguments against the
private Q110 definitions. For example, the three-argument first projection
applied to bottom returns the same two nested constant schemes as its body
under a bottom binding. The shortcut gives success of the original first
test. Its failure says nothing about typability.

The reviewer checked the two inductions from Q115 and the new size arithmetic.
The first application leaves 14-k nodes for its operands. The rows require
0 through 12 leading lambdas and left sizes 0 through 13, including empty
buckets. A projection has 14 leading lambdas and its own proof.

The reviewer also checked that a successful tree lookup verifies exact
term equality. This implication alone cannot prove coverage. The finite
row decisions must succeed, and the two inorder lists must equal the
actual Q118 certificate subjects. The final composition and full replay
remain pending at this checkpoint.
