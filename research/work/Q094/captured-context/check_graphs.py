"""Rebuild the full graph around a marked open operand and track its actual occurrence."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q071"))
from graph import app, lam, literal, measure, quotient, raw
from signed_graph import classify, term_graph


def contexts(mark, identity):
    yield app("w", mark), [1], 0, False
    yield app(mark, "w"), [0], 1, False
    yield app(mark, identity, "w"), [0, 0], 2, False
    yield app(lam("w", mark), identity), [0, 0], 0, True
    yield app(lam("w", app("a", mark)), identity), [0, 0, 1], 0, True
    yield app(lam("w", app(mark, identity)), identity), [0, 0, 0], 1, True
    yield lam("w", app("a", mark)), [0, 1], 0, False


def check(body, path, expected_pending, supplied, extra):
    names = ["w", "y", "a"] + [f"d{i}" for i in range(extra)]
    term = literal(lam(" ".join(names), body))
    assert classify(term_graph(term)[0])[0] == "positive_recursive"
    root, size, made, calls, arrows = raw(term)
    labels = quotient(size, made, arrows)
    graph = measure(labels, made, calls, arrows)
    cur = root
    for _ in names:
        cur = cur.children[0]
    if supplied:
        # The inner w is bound to the identity. Its declaration may be retained in U.
        assert labels[cur.children[0].binder] not in graph["selected"]
    pending = 0
    for child in path:
        if cur.binder is not None:
            pending = max(0, pending - 1)
        else:
            pending = pending + 1 if child == 0 else 0
        cur = cur.children[child]
    assert pending == expected_pending
    outer, supplier = cur.children
    assert labels[supplier.label] in graph["selected"]
    assert graph["producer_links"] == [(labels[outer.label], labels[supplier.label], 0)]
    assert set(graph["conflicts"]) == {labels[outer.label], labels[supplier.label]}


def run():
    identity = lam("v", "v")
    mutual = lam("f g r", app("r", app("f", "g"), app("g", "f")))
    count = captured = 0
    for value in [mutual, lam("k", app("k", mutual))]:
        for observes_w, side in [(False, app("p", value)), (True, lam("h", app("h", app("p", value), "w")))]:
            for client in [app("x", "a"), app("a", app("x", "y"), "x")]:
                mark = app(lam("x", client), lam("p", app(lam("z", "y"), side)))
                for body, path, pending, supplied in contexts(mark, identity):
                    for extra in [0, 2]:
                        check(body, path, pending, supplied, extra)
                        count += 1
                        captured += int(observes_w and supplied)
    print(f"{count} positive two-head contextual terms passed, including {captured} capturing an externally supplied binder.")


if __name__ == "__main__":
    run()
