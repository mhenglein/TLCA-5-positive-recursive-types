"""Replay the Q055 control graphs on the original de Bruijn terms."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Q004"))
from signed_graph import classify, omega_filter, term_graph


def lam(body):
    return ("lam", body)


def app(fn, arg):
    return ("app", fn, arg)


def numeral(count):
    body = 0
    for _ in range(count):
        body = app(1, body)
    return lam(lam(body))


def supplied_pair(m, n, i, j):
    run_push = app(app(numeral(m), numeral(n)), 2)
    run_peel = app(app(numeral(i), numeral(j)), 1)
    client = lam(lam(lam(app(run_peel, app(run_push, 0)))))
    return lam(app(app(client, lam(lam(1))), lam(app(0, 1))))


def returns_to(nodes, start):
    pending = list(nodes[start] or ())
    seen = set()
    while pending:
        v = pending.pop()
        if v == start:
            return True
        if v not in seen:
            seen.add(v)
            pending.extend(nodes[v] or ())
    return False


def main():
    for args, expected_nodes, loop in [
        ((2, 2, 1, 1), 15, (4, 13)),
        ((2, 2, 2, 2), 14, (3, 12)),
        ((1, 1, 1, 1), 17, None),
        ((0, 0, 0, 0), 21, None),
    ]:
        nodes, _, lambdas, calls = term_graph(supplied_pair(*args))
        cyclic = [v for v in range(len(nodes)) if returns_to(nodes, v)]
        assert len(nodes) == expected_nodes
        if loop is None:
            assert not cyclic and classify(nodes) == ("simple", [])
        else:
            v, arg = loop
            assert cyclic == [v] and nodes[v] == (arg, v)
            assert v in lambdas & calls
            assert classify(nodes) == ("positive_recursive", [])
            assert omega_filter(nodes, lambdas, calls) == "unresolved"
        print(args, len(nodes), classify(nodes)[0], loop)

    for n in range(5):
        word = 0
        for index in [1] * n + [2] * n:
            word = app(index, word)
        client = lam(lam(lam(app(lam(1), word))))
        term = lam(app(app(client, lam(lam(1))), lam(app(0, 1))))
        nodes, _, lambdas, calls = term_graph(term)
        cyclic = [v for v in range(len(nodes)) if returns_to(nodes, v)]
        if n < 2:
            assert len(nodes) == (14, 12)[n] and not cyclic
        else:
            assert len(nodes) == 9 and cyclic == [7] and nodes[7] == (6, 7)
            assert 7 in lambdas & calls and classify(nodes) == ("positive_recursive", [])
        print("discard", n, len(nodes), classify(nodes)[0])

    def post(i):
        return lam(lam(app(i + 2, app(1, 0))))
    callback = lam(lam(lam(app(app(2, app(2, 1)), app(1, 0)))))
    inner = app(app(0, post(2)), 3)
    body = app(app(app(0, post(3)), inner), 1)
    client = lam(lam(lam(app(lam(body), callback))))
    nodes, root, lambdas, calls = term_graph(lam(app(app(client, lam(lam(1))), lam(app(0, 1)))))
    assert len(nodes) == 12 and root == 11
    assert [v for v in range(len(nodes)) if returns_to(nodes, v)] == [10]
    assert nodes[10] == (9, 10) and 10 in lambdas & calls
    assert classify(nodes) == ("positive_recursive", [])
    print("shared B", len(nodes), "positive_recursive", (10, 9))


if __name__ == "__main__":
    main()
