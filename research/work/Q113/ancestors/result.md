# Searching for shorter beta ancestors

A closed term of at most 23 nodes cannot reach any of the 12,094 graph-positive literal targets of sizes 24 through 27 in one or two beta steps, according to this exhaustive Python check. There is no restriction on the size of an intermediate term. The targets are precisely the members of the earlier literal grammar that pass its positive graph test. The checked 24-node separator is among them. Other target families and longer paths remain open. [Target generation](../../Q110/compact/census.md) · [Known witness](../../../../formal/Problem5/Work/Q110Identity.lean)

## Inverting a step which uses its argument

Choose the contracted region and mark every copy of the argument in its result. Move each copy out through the crossed binders, rejecting any capture. Equal transported arguments have equal size, so distinct copies cannot contain one another. If the argument has w nodes and appears k times, the predecessor size minus the result size is 2 + w − k(w − 1). For k ≥ 1 this is at most three. The program enumerates all nonempty choices of equal copies, including single copies and variables, and contracts each reconstructed redex forward. It found 1,540 distinct intermediates for the 18 targets of size 24. All have size 27. For the 220 targets of size 25, there were 62 intermediates of size 27 and 20,078 of size 28. [Inverse steps](two_steps.py)

For a shorter first predecessor, sharing must save at least the difference between the intermediate size and 23. Counting equal subtree shapes with all variable names forgotten gives an upper bound on the possible saving. Every surviving case runs the original capture-avoiding inverse check. A computed ancestor is reported as a hit for follow-up typing. [First-step checker](../../Q110/compact/beta_predecessors.py)

## Inverting an erasing last step

At an arbitrary target position insert an application whose operator ignores its argument and returns the original region. Leave its erased argument as one hole. Every possible erasing predecessor has this form, including ones with arbitrarily large arguments.

A first contraction wholly inside the hole leaves every visible node in its source. Such a source already contains at least the target's node count. For a smaller source, consider its first redex at any other position. Its argument must be duplicated. At least one copied argument must lie wholly in the fixed part of the redex result. If all copies lie inside the hole, the fixed target is still present in the source. If one copy contains the hole, every other copy is disjoint from it. These cases exhaust the relative positions in a tree.

Enumerate each such fixed copy and transport it to the first redex. For that argument, reconstruct the smallest possible body by induction on the pattern. Where a lifted copy matches, one bound variable suffices and is minimal. At other visible nodes the constructor is forced. An existing variable keeps its reference across the extra binder. Inside a hole the new bound variable has size one. A hole outside the first redex takes an in-scope variable, or identity when closed. The program checks every reported source by running both contractions forward. This handles the erased position without imposing a maximum size on the deleted argument. [Missing-subtree matcher](erasing.py)

## Reproduction

Run these commands from the repository root with Python 3.12.

```sh
python3.12 -B research/work/Q113/ancestors/two_steps.py 24 25
python3.12 -B research/work/Q113/ancestors/check_forward.py
```

The forward control uses its own capture-avoiding substitution and enumerates all closed sources through twelve nodes. Six distinct targets larger than twelve are reachable with an erasing second step. The inverse matcher recovers a small source in every case and the independent forward reducer reaches the target again. The programs also agree for all 1,915 targets of size nine using sources through size eight. [Forward controls](check_forward.py)

## Larger target sets and a third contraction

The same two-step calculation covers all 1,571 size-26 and all 10,285 size-27 targets with passing graphs. No closed source through size 23 reaches any of them in one or two steps. The exact counts of distinct non-erasing intermediates follow.

| Target size | Targets | Intermediate size | Distinct intermediates |
| --- | ---: | ---: | ---: |
| 26 | 1,571 | 28 | 538 |
| 26 | 1,571 | 29 | 155,352 |
| 27 | 10,285 | 29 | 4,115 |
| 27 | 10,285 | 30 | 1,095,321 |

Run `python3.12 -B research/work/Q113/ancestors/two_steps.py 26 27` to reproduce these rows.

For the specific Lean witness of size 24, require only that the final step uses its argument. Its 87 distinct non-erasing predecessors have 4,580 distinct non-erasing predecessors between them. The middle step can also erase, which is covered separately by the missing-subtree matcher. The three-step check still finds no source through 23 nodes. It verifies the exact target syntax in Lean before searching. Three-step paths ending in erasure remain open. [Reproduction](three_steps.py)
