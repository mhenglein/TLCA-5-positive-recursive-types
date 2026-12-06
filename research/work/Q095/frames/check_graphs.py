"""Test repeated selected frames of one externally headed supplier on all short application clients."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


@cache
def clients(leaves):
    if leaves == 1:
        return ("x", "a", "y")
    return tuple(app(f, u) for k in range(1, leaves) for f in clients(k) for u in clients(leaves - k))


def run():
    identity = lam("w", "w")
    side = lam("h", app("h", app("p", identity), app("r", identity)))
    supplier = lam("p r", app(lam("z", "y"), side))
    counts = Counter()
    for leaves in range(1, 6):
        for client in clients(leaves):
            term = literal(lam("y a", app(lam("x", client), supplier)))
            counts["tested"] += 1
            status = classify(term_graph(term)[0])[0]
            if status == "negative_cycle":
                continue
            assert status in {"simple", "positive_recursive"}
            counts["positive"] += 1
            root, size, made, calls, arrows = raw(term)
            labels = quotient(size, made, arrows)
            graph = measure(labels, made, calls, arrows)
            first = root.children[0].children[0].children[1]
            second = first.children[0]
            if labels[first.label] not in graph["selected"]:
                continue
            counts["positive_selected"] += 1
            assert labels[first.binder] in graph["selected"] and labels[second.binder] in graph["selected"]
            assert labels[first.label] != labels[second.label] and len(graph["conflicts"]) >= 3
    assert counts == {"tested": 3873, "positive": 529, "positive_selected": 347}
    print("3,873 clients, 529 source-positive, 347 also select W. Each of those 347 has at least three heads.")


if __name__ == "__main__":
    run()
