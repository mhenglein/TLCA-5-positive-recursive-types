"""Bounded search for reciprocal links in positive closed terms."""
from __future__ import annotations
import argparse
import json
from collections import Counter
from pathlib import Path
import sys
Q075 = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Q075))
from controls import measure, mutual, quotient, raw, term_count, terms  # noqa: E402
from signed_graph import classify, term_graph  # noqa: E402

def scan(limit: int) -> dict[str, object]:
    rows, total, witnesses = [], Counter(), []
    for size in range(1, limit + 1):
        row = Counter()
        for term in terms(size, 0):
            row["terms"] += 1
            nodes, _, _, _ = term_graph(term)
            status, _ = classify(nodes)
            row[status] += 1
            if status != "positive_recursive":
                continue
            _, graph_size, producers, calls, triples = raw(term)
            graph = measure(quotient(graph_size, producers, triples), producers, calls, triples)
            if mutual(graph["producer_links"]):
                row["reciprocal"] += 1
                if len(graph["conflicts"]) == 2:
                    row["two_head_reciprocal"] += 1
                    witnesses.append({"size": size, "term": term, "conflicts": graph["conflicts"], "links": graph["producer_links"]})
        assert row["terms"] == term_count(size, 0)
        total.update(row)
        rows.append({"size": size, **row})
    return {"limit": limit, "rows": rows, "totals": dict(total), "reciprocal_witnesses": witnesses}

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.through < 1: parser.error("--through must be positive")
    result = json.dumps(scan(args.through), indent=2, sort_keys=True) + "\n"
    if args.output is not None: args.output.write_text(result)
    print(result, end="")

if __name__ == "__main__": main()
