"""Independent finite shape constraints and literal raw-term normalization controls."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Q004"))
from signed_graph import certificate, term_graph


def flow(a, b):
    return a == "empty" or b == "store" or a == b


def push(a, b):
    return b == "store" or (isinstance(b, tuple) and flow(a, b[1]))


def peel(a, b):
    return a == "empty" or (isinstance(a, tuple) and flow(a[1], b))


def lam(m):
    return ("lam", m)


def app(f, a):
    return ("app", f, a)


def shift(t, cutoff=0):
    if isinstance(t, int):
        return t + int(t >= cutoff)
    if t[0] == "lam":
        return lam(shift(t[1], cutoff + 1))
    return app(shift(t[1], cutoff), shift(t[2], cutoff))


def replace(t, arg, depth=0):
    if isinstance(t, int):
        if t == depth:
            return arg
        return t - int(t > depth)
    if t[0] == "lam":
        return lam(replace(t[1], shift(arg), depth + 1))
    return app(replace(t[1], arg, depth), replace(t[2], arg, depth))


def step(t):
    if isinstance(t, int):
        return None
    if t[0] == "lam":
        body = step(t[1])
        return None if body is None else lam(body)
    f, a = t[1:]
    if isinstance(f, tuple) and f[0] == "lam":
        return replace(f[1], a)
    head = step(f)
    if head is not None:
        return app(head, a)
    arg = step(a)
    return None if arg is None else app(f, arg)


def main():
    leaves = ["empty", "store"]
    shapes = leaves
    for _ in range(2):
        shapes = leaves + [(a, b) for a in shapes for b in shapes]
    joint = [(a, b) for a in shapes for b in shapes if push(a, b) and peel(a, b)]
    assert joint and not any(flow(b, a) for a, b in joint)
    assert any(push(a, b) and flow(b, a) for a in shapes for b in shapes)
    assert any(peel(a, b) and flow(b, a) for a in shapes for b in shapes)
    print(f"{len(shapes)**2} finite interfaces; {len(joint)} admit both operations; none also close a repeated step")

    k, p = lam(lam(1)), lam(app(0, 2))
    iterator = 0
    for n in range(17):
        term = lam(app(lam(app(lam(app(1, k)), app(0, p))), lam(lam(iterator))))
        nodes, *_ = term_graph(term)
        certificate(nodes)
        value = term
        while (following := step(value)) is not None:
            value = following
        expected = n
        for _ in range(n + 2):
            expected = lam(expected)
        assert value == expected, (n, value, expected)
        iterator = app(1, iterator)
    print("17 independent positive graph certificates and normal forms for literal counts 0 through 16")


if __name__ == "__main__":
    main()
