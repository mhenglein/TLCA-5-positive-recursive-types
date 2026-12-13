# A bounded experiment at seventeen nodes

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7678847882).
Base 904ad2b. The size-16 coverage replay is separate.

Use C167 with the original two tests, the three redex cuts and the
repeated head inequality of C171. Avoid generating an entire large
operator when its argument must be a variable. Only applications can
serve as such operators. Split them before enumerating their children.

Compare the ordered survivors at 16 with the C167 export after an
independent C171 filter. Check both counts against the structural
recurrence. At 17 classify each graph, verify the negative walks, and
look for positive cases beyond the existing strict System F search.
Every reported count is computational. This experiment supplies no
bound. Interrupted results are unknown.

## Result and reproduction

At f59b62e, Python 3.12.5 and Lean 4.33.1, the scan took 478 seconds
on the shared host. Each process had a 600 second CPU limit. The peak
resident size was about 1.6 GB. Use an existing C167 export in place
of the first command when available. Choose a fresh scratch directory.

```sh
work=$(mktemp -d)
python3.12 -B research/work/Q110/sixteen/restricted.py 16 --show-terms > "$work/keep16"
nice -n 15 python3.12 -B research/work/Q110/seventeen/scan.py "$work/keep16" "$work/out"
python3.12 -B research/work/Q110/strict-sixteen/infer.py "$work/out/size17.jsonl" > "$work/misses"
wc -l "$work/misses"
```

| Stage | 16 nodes | 17 nodes |
| --- | ---: | ---: |
| Restricted applications | 1,372,734 | 6,699,970 |
| First test | 1,301,261 | 6,315,181 |
| Ordinary test | 8,316 | 49,586 |
| Redex cuts | 34,727 | 196,495 |
| Repeated head | 21,884 | 104,205 |
| Remaining odd walks | 5,111 | 27,206 |
| Remaining graph passes | 1,435 | 7,297 |

Rows after the first count disjoint outcomes in test order. The restricted
count agrees at every prefix depth with the [recurrence](../head/combined.py).
The ordered list of 6,546 remaining size-16 subjects agrees exactly with
the independent filter of the C167 export. At 17 the 34,503 survivors
are distinct and scoped. Each negative walk closes, traverses the stated
edges and has an odd number of input edges. The graph construction and
the two early typing tests have no independent size-17 replay here.

SHA-256 of compact JSON term lines in export order with final newlines
for size 17, grouped by verdict, is

- negative cycle `7a6c52dfaddd92e9bad7e86185a2b641494491c7a380d0760f2468a25cbcd240`
- graph pass `978178f8a85e4ebb7b58149f6f5f5a6b1170f9dd3e5433d4b956e100681ca87a`.

The strict System F search produced candidate derivations for 7,241
and missed 56. Misses say nothing about non-typability. The next steps
are to check actual derivations, prove source exclusions and connect
both lists to a universal coverage proof. Enumeration cannot replace
any of those steps.
