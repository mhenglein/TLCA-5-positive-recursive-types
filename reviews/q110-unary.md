# Independent review of the unary callback rule

At 985e548 the reader checked all seven derivation rules and the
substitution, weakening and conversion lemmas. A fresh input variable
has plain status. It cannot be used as a uniform or shared function.
The constructor chosen at each call can mention the bound type variable.
The checker preserves the raw subject, including redexes.

The reader reproduced the generated table in memory and matched each
of its 56 entries to the ordered search misses. All entries are distinct,
closed, size 17 and occur exactly once in the positive portion of the
bounded scan. The external choice of the subjects is a computational
comparison. Lean proves their typings. The first build log lacked
explicit kernel completion lines, so the final replay records these
for each module separately.

At dff118b the reader verified the syntax translation and the
definitional equality with C144. Only the first binder of a lambda
supplied to the distinguished f becomes rigid. Other lambda binders
are ordinary. The example demonstrates one exception, without implying
that all exceptions yield separation.

The reader checked the semantic refinement at 54720ca. Under each
binder f retains one input D. Either prohibited variable argument
would force D = D → S. The reader identified an implicit induction
in the passage from the syntax to the two formal grammars. The new
Q110UnaryNecessary module at 2f28aa8 makes this step explicit.

On the final pass the reader verified that Unary recurses into both
bodies, Inputs follows the index of f, and Calls marks the first
lambda only when it is passed to f. The translation and closure
arguments now give the stated necessity directly for arbitrary k.
The conclusion uses the recursive predicate Calls. The application
r U described in the claim unpacks that predicate. The controls
include the real witness and a shadowing countercheck.
