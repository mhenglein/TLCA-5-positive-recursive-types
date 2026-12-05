"""Check positivity of the literal passing and failing fixed-observer controls."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Q004"))
from signed_graph import classify, term_graph


def lam(body):
    return ["lam", body]


def app(fn, arg):
    return ["app", fn, arg]


identity = lam(0)
observer = lam(app(0, identity))
half = lam(lam(app(app(3, 1), 1)))
bad_head = lam(lam(app(app(0, half), half)))
two = lam(lam(app(1, app(1, 0))))
kestrel = lam(lam(1))
numeral_operand = lam(app(app(app(0, two), two), kestrel))


def observed(head, count):
    body = app(0, head)
    for _ in range(count):
        body = app(body, identity)
    return app(observer, lam(body))


if __name__ == "__main__":
    for name, raw, expected in [
        ("identity", observed(identity, 0), "simple"),
        ("numeral 22K", app(observer, numeral_operand), "positive_recursive"),
        ("masked W W", observed(bad_head, 2), "negative_cycle"),
    ]:
        nodes, root, _, _ = term_graph(raw)
        result, walk = classify(nodes)
        print(f"{name}: {result}, root {root}, {len(nodes)} classes, walk {walk}")
        assert result == expected
