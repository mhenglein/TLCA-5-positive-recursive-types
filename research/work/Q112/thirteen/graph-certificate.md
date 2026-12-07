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

The axiom audit lists the exact standard Lean dependencies of each public result. [Audit inventory](../../../../formal/audit.json)

## Size-13 export scope

The checked residual export has 2,165 closed terms.  The existing ordinary
verifier covers 1,430, four are the known positive-recursive terms, and 731
are classified as negative cycles.  Their walk lengths are:

```text
1: 202   2: 385   3: 117   4: 26   6: 1
```

The sole six-edge walk has sides
`output, output, input, output, output, output` and repeats a graph vertex.

The [canonical table](../../../../formal/Problem5/Work/Q112SizeThirteenList.lean) lists all 731 subjects. For each subject the [proof generator](../coverage/certify_thirteen.py) starts from variable lookups, lambda arrows and application arrows at actual syntax positions. It records type equalities and uses arrow injectivity when two arrows share their parent value. Each edge in the chosen walk has a Lean equality proof. [All source exclusions](../../../../formal/Problem5/Work/Q112RawThirteen.lean)

The original six-edge walk for row 574 has an [independent direct proof](row574.lean). That term also contains λg.g (λz.g). If g has value G, the two syntax rules force G = (Z→G)→R. Following one input and then one output returns to G with odd input parity. The generated proof uses this shorter contradiction. Both proofs identify the same raw row.

From the repository root run:

```sh
python3.12 -B research/work/Q112/coverage/certify_thirteen.py
lake --dir formal build Problem5.Work.Q112SizeThirteen
(cd formal && lake env leanchecker Problem5.Work.Q112RawThirteen && lake env leanchecker Problem5.Work.Q112SizeThirteen)
(cd formal && lake env lean ../research/work/Q112/thirteen/row574.lean)
```

The Python command compares the generated source with the committed file. Add `--write` to regenerate the certificate source. Lean also checks that the list of proved subjects equals the list used in the exhaustive thirteen-node cover. [Universal lower bound](../../../claims/C152.md)
