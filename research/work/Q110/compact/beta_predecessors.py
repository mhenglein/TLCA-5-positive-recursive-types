"""Test whether one beta contraction links a <=23-node term to the literal family."""
from collections import defaultdict
from functools import cache
from itertools import combinations, product

from literal_census import checked, classify, term_graph


@cache
def nodes(t):
    return 1 if isinstance(t, int) else 1 + sum(nodes(child) for child in t[1:])


def subterms(t, path=(), depth=0):
    yield path, t, depth
    if not isinstance(t, int):
        for edge, child in enumerate(t[1:], 1):
            yield from subterms(child, (*path, edge), depth + (t[0] == "lam"))


def outside(t, crossed, local=0):
    """Transport a copy across crossed binders, rejecting variable capture."""
    if isinstance(t, int):
        if t < local:
            return t
        if t < local + crossed:
            raise ValueError("argument depends on a crossed binder")
        return t - crossed
    return (t[0], *(outside(x, crossed, local + (t[0] == "lam")) for x in t[1:]))


def replace(t, selected, shift=False, path=(), depth=0):
    if path in selected:
        return selected[path]
    if isinstance(t, int):
        return t + (shift and t >= depth)
    return (t[0], *(replace(x, selected, shift, (*path, i), depth + (t[0] == "lam"))
                    for i, x in enumerate(t[1:], 1)))


def contract(body, argument, depth=0):
    if isinstance(body, int):
        if body == depth:
            return argument
        return body - (body > depth)
    if body[0] == "lam":
        return ("lam", contract(body[1], replace(argument, {}, shift=True), depth + 1))
    return ("app", contract(body[1], argument, depth), contract(body[2], argument, depth))


def predecessors(t, cap):
    """Return every smaller predecessor in one contraction, at any subterm."""
    size = nodes(t)
    assert cap < size
    for at, region, _ in subterms(t):
        copies = defaultdict(list)
        for path, child, depth in subterms(region):
            if nodes(child) < 2:
                continue
            try:
                argument = outside(child, depth)
            except ValueError:
                continue
            copies[argument].append((path, depth))
        for argument, sites in copies.items():
            width = nodes(argument)
            for count in range(2, len(sites) + 1):
                # Add the binder, root application and one shared argument.
                # Replace each copied argument by one variable occurrence.
                size_before = size + 2 + width - count * (width - 1)
                if size_before > cap:
                    continue
                for chosen in combinations(sites, count):
                    body = replace(region, dict(chosen), shift=True)
                    assert contract(body, argument) == region
                    before = replace(t, {at: ("app", ("lam", body), argument)})
                    assert nodes(before) == size_before
                    yield before


def main():
    # A two-node argument can already save a node when it occurs five times.
    identity = ("lam", 0)
    expression = identity
    for _ in range(4):
        expression = ("app", expression, identity)
    assert any(predecessors(expression, nodes(expression) - 1))
    expected = {24: (4828, 18), 25: (25984, 220), 26: (139555, 1571), 27: (744299, 10285)}
    for size, counts in expected.items():
        total = passed = before = 0
        for k in range(size - 19):
            for n in range(9, size - k - 3 - 8 + 1):
                clients = checked(n, k + 1, "identity", "peel", 3)
                callbacks = checked(size - k - 3 - n, k + 1, "zero", "one", 12)
                for client, callback in product(clients, callbacks):
                    term = ("app", ("lam", client), ("lam", callback))
                    for _ in range(k):
                        term = ("lam", term)
                    total += 1
                    if classify(term_graph(term)[0])[0] == "negative_cycle":
                        continue
                    passed += 1
                    before += sum(1 for _ in predecessors(term, 23))
        assert (total, passed) == counts
        print(f"{size} nodes: {total} terms, {passed} passing graphs, {before} shorter predecessors")
        assert before == 0


if __name__ == "__main__":
    main()
