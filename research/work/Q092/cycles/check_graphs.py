"""Check the proposed n-cycle in its literal producer-only graph."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


def cycle_term(length):
    nodes = ["f"] + [f"p{i}" for i in range(1, length)]
    constant = lam("x", "t")
    body = "k"
    for left, right in zip(nodes, nodes[1:]):
        body = app(body, app(left, constant), app(left, right))
    body = app(body, app(nodes[-1], nodes[0]))
    return literal(lam(" ".join(nodes[1:] + ["t", "k"]), app(lam("f", body), constant)))


def run():
    for length in range(2, 13):
        term = cycle_term(length)
        source = classify(term_graph(term)[0])[0]
        assert source == ("positive_recursive" if length % 2 == 0 else "negative_cycle")
        _, size, made, use, arrows = raw(term)
        graph = measure(quotient(size, made, arrows), made, use, arrows)
        heads = set(graph["conflicts"])
        links = graph["producer_links"]
        assert len(heads) == len(links) == length + 1
        assert all(depth == 0 for _, _, depth in links)
        step = {a: b for a, b, _ in links}
        assert set(step) == heads
        roots = heads - set(step.values())
        assert len(roots) == 1
        origin = roots.pop()
        start = step[origin]
        seen, vertex = set(), start
        while vertex not in seen:
            seen.add(vertex)
            vertex = step[vertex]
        assert vertex == start and seen == heads - {origin}
    print("Lengths 2 through 12: one outside head, one full cycle; source passes exactly the even lengths.")


if __name__ == "__main__":
    run()
