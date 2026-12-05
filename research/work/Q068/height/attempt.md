# Three-level grading for a one-way link

## Result

`formal/Problem5/Work/Q068Height.lean` proves a graph-only grading theorem for
the one-way case in #69. Suppose a producer-deterministic graph has two
distinct conflict heads `p` and `q`, every conflict head is one of those two,
`p` links to `q`, `q` does not link to `p`, and no head links to itself. Define
the level of a vertex by the highest distinguished head reachable from it by
selected producer-output paths:

```text
level v = 2  if v reaches p
          1  if v does not reach p but reaches q
          0  otherwise
```

The theorem `threeLevelGrading` proves three precise properties.

1. Every level is at most two.
2. A selected producer output has zero cost. Its result level is at most the
   producer level.
3. A conflict input is strictly below its conflict head.

The proof uses only `Through`, `ConflictAt` and `Link` from
`Q071ProducerEdges`. The level-2 case is excluded at the input of `p` by a
self-link. At the input of `q`, level 2 would give the forbidden reverse link,
and level 1 would give a self-link.

The corollary `gradingLinkDecreases` says every link strictly decreases this
level. `noReciprocalFromGrading` therefore rules out links in both directions
for any graph carrying this grading. This gives a compact reciprocal
obstruction under an explicit, checkable interface.

## Boundary of the result

This is not yet a System F typing theorem. The existing two-level
`Q071ProducerEdges.Split` construction uses one low predicate and therefore
rejects every link. The three-level statement records the missing invariant
without claiming that its numeric levels can be substituted directly into
that two-level package proof. A target construction must add a rank-indexed
package argument or another way to pay for the one permitted descent.

The assumptions are intentionally graph-level. A positive source realization
supplies the no-self-link premise through `Q071Principal.noSelfLink`, while a
principal graph with exactly two heads supplies the conflict cover. Connecting
those facts to `Q073Reduction.AtMostTwo` and a particular positive term is an
integration task for the coordinator.

## Checks

```sh
cd formal
lake build Problem5.Work.Q068Height
lake env leanchecker Problem5.Work.Q068Height
```

Both checks pass on base `e9842705a1ba71d612303dc95a6ed1fbf5492d71`.
