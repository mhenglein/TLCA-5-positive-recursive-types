"""Locate true directed cycles in Q071's fixed finite comparison corpus."""
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Q071"))
from graph import cases, compare, distances

EXPECTED = {
    "S(S(SK)(K(SK)))K(KS)": (32, 24, 55),
    "S(S(SK)(K(SK)))K(KK)": (27, 23, 45),
}


def main():
    seen = {}
    total = 0
    for group, name, term in cases():
        total += 1
        data = compare(term)
        graph = data["relational"]
        links = {(a, b): d for a, b, d in graph["producer_links"]}
        outgoing = defaultdict(set)
        for a, b in links:
            outgoing[a].add(b)
        if not any(a in distances(outgoing, b) for a, b in links):
            continue
        mutual = [(a, b, d, links[b, a]) for (a, b), d in links.items() if a < b and (b, a) in links]
        assert group == "SK" and data["source"] == "positive_recursive"
        assert mutual == [(8, 10, 0, 1)]
        seen[name] = (graph["classes"], len(graph["conflicts"]), len(links))
    assert total == 266 and seen == EXPECTED
    for name, (nodes, conflicts, links) in seen.items():
        print(f"{name}: {nodes} classes, {conflicts} conflicts, {links} links, 8→10[0] and 10→8[1]")
    print(f"{len(seen)} of {total} subjects have a directed cycle on the producer-only graph.")


if __name__ == "__main__":
    main()
