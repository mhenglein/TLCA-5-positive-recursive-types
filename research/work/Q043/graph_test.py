"""Check the least consumer set, actual mutually recursive outputs and controls."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "Q022/callbacks"))
from check_graphs import app, cyclic_nodes, lam, literal
from signed_graph import certificate, classify, omega_filter, term_graph


def least_set(nodes, producers, functions):
    selected = set(functions)
    pending = list(functions)
    while pending:
        v = pending.pop()
        if v in producers:
            result = nodes[v][1]
            if result not in selected:
                selected.add(result)
                pending.append(result)
    conflicts = sorted(v for v in selected & producers if nodes[v][0] in selected)
    return selected, conflicts


def ring(size):
    if size < 1:
        raise ValueError("A ring must have at least one function.")
    f = [f"f{i}" for i in range(size)]
    x = [f"x{i}" for i in range(size)]
    h = [f"h{i}" for i in range(size)]
    observations = []
    for i in range(size):
        observations += [
            app(h[i], f[i]),
            app(h[i], app(f[i-1], x[i-1])),
            app(h[i], lam("a", f[(i + 1) % size])),
        ]
    observations.append(app(lam("v", "z"), "w"))
    return literal(lam(" ".join(f + x + h + ["k", "z", "w"]), app("k", *observations)))


def brute(nodes, producers, functions):
    # Any feasible set may be restricted to functions and lambda result children.
    extras = sorted({nodes[v][1] for v in producers} - functions)
    for bits in range(1 << len(extras)):
        chosen = functions | {v for i,v in enumerate(extras) if bits & (1 << i)}
        if all(nodes[v][0] not in chosen and nodes[v][1] in chosen for v in chosen & producers):
            return True
    return False


def check_ring(n):
    nodes, _, producers, functions = term_graph(ring(n))
    selected, conflicts = least_set(nodes, producers, functions)
    cyclic = cyclic_nodes(nodes)
    assert len(cyclic) == n and cyclic <= producers & functions
    v = first = min(cyclic)
    visited = set()
    while v not in visited:
        visited.add(v)
        dom, v = nodes[v]
        assert dom not in selected
    assert v == first and visited == cyclic and not conflicts
    assert classify(nodes)[0] == "positive_recursive"
    assert omega_filter(nodes, producers, functions) == "unresolved"
    if n <= 2:
        assert brute(nodes, producers, functions)
        certificate(nodes)  # Includes independent replay of each positive μ equation.
    return len(nodes), len(selected)


def main():
    for n in range(1, 13):
        count, selected = check_ring(n)
        print(f"Output ring {n}: {count} graph vertices, {selected} selected, no input conflict.")
    i = lam("x", "x")
    k = lam("x y", "x")
    two = lam("f x", app("f", app("f", "x")))
    w = lam("x y", app("x", "x"))
    for name, raw, expected in [
        ("I", i, True), ("K", k, True), ("22K", app(two, two, k), False),
        ("W W", app(w, w), False),
    ]:
        nodes, _, producers, functions = term_graph(literal(raw))
        _, conflicts = least_set(nodes, producers, functions)
        assert (not conflicts) == expected == brute(nodes, producers, functions)
        print(f"{name}: {len(conflicts)} input conflicts.")
    print(json.dumps({"status": "PASS", "summary": "All twelve output rings and four designated controls agree."}))


if __name__ == "__main__":
    main()
