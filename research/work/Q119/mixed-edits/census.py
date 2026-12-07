"""Classify the Q119 mixed-edit corpus and prepare strict-Fω search input.

With no input argument, the corpus is regenerated from the checked Lean
24-node witness by ``generate.py``.  An explicit JSON input remains supported
for byte-for-byte replay of an archived export.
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
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    output = Path(sys.argv[2]) if len(sys.argv) > 2 else Path("/tmp/q119-positive.jsonl")
    if source is None:
        from generate import export
        _, _, terms = export(ROOT, 15, 24)
        source_label = "Q110Identity.witness"
    else:
        terms = json.loads(source.read_text())
        source_label = str(source)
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
    print("source", source_label)
    print("terms", len(terms))
    print("counts", dict(sorted(counts.items())))
    print("positive sizes", {n: by_size[(n, "positive_recursive")] for n in range(15, 24)})
    print("simple sizes", {n: by_size[(n, "simple")] for n in range(15, 24)})
    print("negative sizes", {n: by_size[(n, "negative_cycle")] for n in range(15, 24)})


if __name__ == "__main__":
    main()
