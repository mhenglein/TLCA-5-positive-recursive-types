# Q075 witness search
Result: an independent bounded search found no positive-recursive closed term with a reciprocal producer-link pair through 13 raw syntax nodes. This includes no term with exactly two conflicting principal classes. It visits every closed de Bruijn term at each size, classifies the source graph, computes the least producer-only quotient, and tests both ordered link directions.
The cumulative census through size 13 contains 753,908 closed terms. It has 10,459 positive-recursive terms and no reciprocal pair. The size-13 row has 580,466 terms, of which 8,733 are positive-recursive. The earlier census through size 12 is reproduced as a prefix of this run.
This is computational evidence only. It gives no bound beyond 13 nodes and does not prove that an arbitrary positive term with two conflicts cannot have opposite links. The graph-only hypotheses do not settle the question because an abstract deterministic two-label graph can have a reciprocal cycle. A term-realization argument must use raw lambda and application sites.
Reproduce from the repository root with:
    python3.12 research/work/Q075/witness/census.py --through 13 --output /tmp/q075-census13.json
The script imports research/work/Q075/controls.py for the canonical term enumerator, quotient, and link calculation. It independently counts each term, checks term_count, and stores any reciprocal witness in the JSON output. On Python 3.12.5 this run took about 94 seconds.
Base revision: e9842705a1ba71d612303dc95a6ed1fbf5492d71.
