"""Independent named-term construction and Q004 parity/role checks on bounded circuits."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q004"))
from signed_graph import certificate, classify, omega_filter, term_graph, verify


def app(f, *args):
    for a in args:
        f = ("app", f, a)
    return f


def lam(names, body):
    for name in reversed(names.split()):
        body = ("lam", name, body)
    return body


def bind(name, expr, body):
    return app(lam(name, body), expr)


def literal(t, ctx=()):
    if isinstance(t, str):
        return ctx.index(t)
    if t[0] == "lam":
        return ("lam", literal(t[2], (t[1],) + ctx))
    return ("app", literal(t[1], ctx), literal(t[2], ctx))


identity = lam("z", "z")
seed = lam("a", identity)
compose = lam("p q z", app("p", app("q", "z")))
witness = lam("z", app("z", seed))


def observe(row, fresh, previous):
    def cut(choice):
        direction, index = choice
        old = previous[index]
        return app(fresh, old) if direction == "call" else app(old, fresh)
    return cut(row[0]) if len(row) == 1 else app(compose, cut(row[0]), cut(row[1]))


def captured(left, right):
    inner = lam("z", observe(right, "z", ["y"]))
    return bind("b", seed, bind("c", lam("t", observe(left, "t", ["b"])),
                                lam("y", app("c", inner))))


def sample(rows, initial):
    names = [f"v{i}" for i in range(len(rows) + 1)]
    value = names[-1]
    for j, row in reversed(list(enumerate(rows, 1))):
        value = bind(names[j], lam("y", observe(row, "y", names[:j])), value)
    value = bind("v0", initial, value)
    callback = lam("y", app("h", app("y", "v"), app("v", "y")))
    final = bind("s", lam("r", app("r", witness)), app("s", app("s", app("u", callback))))
    return literal(app(lam("u h", bind("v", value, final)), identity))


def choices(previous):
    cuts = list(product(("call", "supply"), range(previous)))
    return [(c,) for c in cuts] + list(product(cuts, repeat=2))


def cyclic_nodes(nodes):
    def reaches(start):
        todo = list(nodes[start] or ())
        seen = set()
        while todo:
            i = todo.pop()
            if i == start:
                return True
            if i not in seen:
                seen.add(i)
                todo.extend(nodes[i] or ())
        return False
    return {i for i in range(len(nodes)) if reaches(i)}


def main():
    circuits = [()] + [(x,) for x in choices(1)] + list(product(choices(1), choices(2)))
    statuses = Counter()
    filters = Counter()
    ranks = Counter()
    initial_values = [(seed, 1)] + [(captured(l, r), 3) for l, r in product(choices(1), repeat=2)]
    for rows, (initial, rank) in product(circuits, initial_values):
        levels = [rank]
        for row in rows:
            levels.append(2 + max(levels[i] for _, i in row))
        ranks[levels[-1]] += 1
        nodes, _, lambdas, calls = term_graph(sample(rows, initial))
        statuses[classify(nodes)[0]] += 1
        filters[omega_filter(nodes, lambdas, calls)] += 1
        assert classify(nodes)[0] == "positive_recursive"
    # Certificate size grows rapidly. Replay one instance that shares both old values.
    example = ((("call", 0), ("supply", 0)), (("call", 0), ("supply", 1)))
    nodes, root, lambdas, calls = term_graph(sample(example, captured(example[0], example[0])))
    verify(nodes, certificate(nodes))
    cyc = cyclic_nodes(nodes)
    print(f"{len(circuits) * len(initial_values)} programs; source {dict(statuses)}; role filter {dict(filters)}")
    print(f"Final callback ranks {dict(sorted(ranks.items()))}")
    print(f"Representative: {len(nodes)} nodes, root {root}, cyclic arrows "
          f"{[(i, nodes[i]) for i in sorted(cyc)]}, mixed cyclic nodes {sorted(cyc & lambdas & calls)}")
    print("Representative positive certificate verified.")


if __name__ == "__main__":
    main()
