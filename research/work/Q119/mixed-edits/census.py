"""Classify the mixed-edit export and prepare the strict-Fω search input.

The input is the private pilot export ``/tmp/q112-combined-large.json``.  It
contains exactly the mixed application-deletion and binder-deletion/rebinding
terms of sizes 15 through 23.  The script deliberately keeps the export and
all generated JSONL outside the repository; only counts and checked results
are recorded in the companion note.
"""

import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/work/Q004"))
from signed_graph import classify, term_graph


def nodes(term):
    if isinstance(term, int):
        return 1
    return 1 + sum(nodes(child) for child in term[1:])


def main():
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/tmp/q112-combined-large.json")
    output = Path(sys.argv[2]) if len(sys.argv) > 2 else Path("/tmp/q119-positive.jsonl")
    terms = json.loads(source.read_text())
    rows = []
    counts = Counter()
    by_size = Counter()
    for term in terms:
        verdict, walk = classify(term_graph(term)[0])
        counts[verdict] += 1
        by_size[(nodes(term), verdict)] += 1
        rows.append({"term": term, "verdict": verdict, "walk": walk})
    if len(terms) != 12985 or counts != Counter({
            "negative_cycle": 11702,
            "simple": 941,
            "positive_recursive": 342,
    }):
        raise AssertionError((len(terms), counts))
    output.write_text("\n".join(json.dumps(row, separators=(",", ":")) for row in rows) + "\n")
    print("terms", len(terms))
    print("counts", dict(sorted(counts.items())))
    print("positive sizes", {n: by_size[(n, "positive_recursive")] for n in range(15, 24)})
    print("simple sizes", {n: by_size[(n, "simple")] for n in range(15, 24)})
    print("negative sizes", {n: by_size[(n, "negative_cycle")] for n in range(15, 24)})


if __name__ == "__main__":
    main()
