# Size-13 negative-cycle bridge

This note records the reusable semantic part of the size-13 obstruction proof.

## Checked result

`formal/Problem5/Work/Q112GraphThirteen.lean` defines `SignedWalk`, a signed
walk over actual `Q038SourceSemantics.Value` assignments.  `false` follows an
arrow input and `true` follows an arrow output.  The theorem
`noOddSignedCycle` proves that a closed signed walk with odd input parity is
impossible for `arrow` values.  `noOddSignedPath` is the useful variant when
the final vertex is identified with the starting vertex by a separate
equality.  The named `noOdd*` lemmas instantiate the bridge for the observed
2-, 3-, 4-, and 6-edge shapes; `noOddOOIOOO` covers the six-edge walk with a
repeated vertex.

The file kernel-checks with:

```text
cd formal
lake env lean Problem5/Work/Q112GraphThirteen.lean
```

No axioms, `sorry`, `native_decide`, or executable assumptions are used.

## Size-13 export scope

The checked residual export has 2,165 closed terms.  The existing ordinary
verifier covers 1,430, four are the known positive-recursive terms, and 731
are classified as negative cycles.  Their walk lengths are:

```text
1: 202   2: 385   3: 117   4: 26   6: 1
```

The sole six-edge walk has sides
`output, output, input, output, output, output` and repeats a graph vertex.

This module deliberately does not duplicate the 731-term table.  The table
and row-specific source-equation certificates live in the integration module.
To use this bridge for a row, unfold `Q038SourceSemantics.Equations`, derive
the arrow equalities for the exported walk, then apply the matching `noOdd*`
lemma (or build a `SignedWalk` and apply `noOddSignedPath`).

The bridge is semantic: it rules out every supplied odd source cycle.  It does
not by itself claim that a raw term has such a cycle; that is the separate
finite export and coverage obligation.
