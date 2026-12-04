"""Replay specified principal graphs. Run directly from any working directory."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q004"))
from signed_graph import classify, term_graph


def lam(body):
    return ["lam", body]


def app(fn, arg):
    return ["app", fn, arg]


def branches(m, k):
    if m == 0:
        return k + 1
    first = lam(branches(m - 1, k + 1))
    second = branches(m - 1, k)
    return app(app(app(k + 2, first), second), k)


def audit(name, term, expect_mixed):
    nodes, _, producers, functions = term_graph(term)
    assert classify(nodes)[0] == "positive_recursive"
    cyclic = []
    for start in range(len(nodes)):
        todo = list(nodes[start] or ())
        seen = set()
        while todo:
            nxt = todo.pop()
            if nxt == start:
                cyclic.append(start)
                break
            if nxt not in seen:
                seen.add(nxt)
                todo.extend(nodes[nxt] or ())
    (r,) = cyclic
    data, result = nodes[r]
    assert result == r and nodes[data] is None
    mixed = r in producers and r in functions
    assert mixed == expect_mixed
    print(f"{name}: r={r}, d={data}, lambda={r in producers}, function={r in functions}")


if __name__ == "__main__":
    k = lam(lam(1))
    j = lam(lam(0))
    two = lam(lam(app(1, app(1, 0))))
    c007 = lam(lam(app(app(two, lam(app(0, 1))), lam(2))))
    audit("closed C007", c007, True)
    s = lam(lam(lam(app(app(2, 0), app(1, 0)))))
    comp = app(app(s, app(k, s)), k)
    identity = app(app(s, k), k)
    numeral = app(app(s, comp), identity)
    audit("17-leaf control", app(app(numeral, numeral), k), False)
    for depth in (1, 2, 3, 4):
        client = lam(lam(lam(branches(depth, 0))))
        wrapper = lam(app(lam(app(app(1, app(0, k)), app(0, j))), client))
        audit(f"M_{depth}", wrapper, True)
