# A standalone Lean proof of TLCA Problem 5

A single closed lambda term has a positive recursive type and has no Curry-style System Fω type. The witness here has 28 nodes. The proof quantifies over all well-formed Fω contexts, substitutions and result types at arbitrary finite kinds. [Original question](https://tlca.di.unito.it/opltlca/opltlcasu12.html)

## Check the proof

Run this command from the package directory.

```sh
./check.sh
```

Use Lean 4.33.1 with its Lake and `leanchecker` executables. With elan installed, `elan toolchain install v4.33.1` installs that version. The package uses only Lean's distribution. You can copy this directory to an empty location and run the same command there.

The command builds two proofs from source. The paper's argument works directly on the displayed term. The original proof also checks the route through a single-use lambda expansion. It checks the named expression and a separate transcription with binder indices, the existential statement, and the axiom dependencies of fourteen declarations. Finally, `leanchecker --fresh` replays both proofs and their imports in an empty kernel environment. A successful run ends with `Verified the 28-node separation in a fresh Lean kernel.`

## Read the proof

Start with the [paper](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/main/paper/separation.pdf) and [the Lean argument](Problem5/Paper.lean). The declarations below are in `Problem5.Paper`. The paper numbers its four lemmas so a reader can move between the argument and the source.

| Mathematical step | Lean declaration |
| --- | --- |
| Write the named term and check its binder indices, closedness and size | `displayed`, `displayedCode`, `closed`, `size` |
| Lemma 2. Derive the type using the single equation R = o → R | `positiveTyping`, `namedPositive` |
| Lemma 3. Extract one generic declaration with an independent substitution at each call | `AtInstance`, `sharedDeclaration` |
| Combine the bounds from Lemmas 4 and 5 to exclude one declaration for both gaps | `unequalGaps` |
| Exclude every Fω typing of this term, including in the named calculus | `noOmega`, `noNamedAssignment` |
| Supply the witness for the original existential question | `separation` |

The lower-level proofs explain [why both uses share a declaration](Problem5/Work/Q109SharedDomain.lean), [how a gap bounds the input and output arrow counts](Problem5/Work/Q109EndpointBounds.lean), and [how the four endpoint cases contradict those bounds](Problem5/Work/Q109TelescopeObstruction.lean). The checker reads the [inductive typing rules](Problem5/Omega.lean), [positive recursive rules](Problem5/Positive.lean) and [existential statement](Problem5/Target.lean) directly. CI also compares the [named typing and conversion rules](Rules.lean) with the original library, and compiles the paper's Lean argument against both copies.

The editable paper is [available as LaTeX](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/main/paper/separation.tex). To rebuild the PDF, run `tectonic paper/separation.tex` from the repository root.

The final theorem uses Lean’s propositional extensionality, classical choice and quotient soundness. The [verification file](Verify.lean) records the exact dependencies of each named step. The package requires no search data or certificate tables.

## Size of the extraction

The proof library contains 36 Lean modules and 3,900 physical source lines, including blank lines and comments. The original theorem's transitive imports contain 116 modules and 27,417 lines under `formal/`. These counts exclude the separate verification and rule-printing files. The original syntax, both typing judgments, the target statement and `Solution.lean` are byte-identical in both packages.
