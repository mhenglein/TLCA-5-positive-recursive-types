"""Positive recursive typing for pure terms in de Bruijn notation (TLCA 5)."""

import argparse
from collections import deque
import json


class Equations:
    def __init__(self):
        self.parent = []
        self.arrow = []
        self.equations = []
        self.lambdas = set()
        self.calls = set()

    def node(self, children=None):
        index = len(self.parent)
        self.parent.append(index)
        self.arrow.append(children)
        return index

    def find(self, index):
        while self.parent[index] != index:
            self.parent[index] = self.parent[self.parent[index]]
            index = self.parent[index]
        return index

    def graph(self, root):
        while self.equations:
            a, b = (self.find(i) for i in self.equations.pop())
            if a == b:
                continue
            self.parent[b] = a
            left, right = self.arrow[a], self.arrow[b]
            if left is None:
                self.arrow[a] = right
            elif right is not None:
                self.equations.extend(zip(left, right))
        roots = [i for i, p in enumerate(self.parent) if i == p]
        number = {i: n for n, i in enumerate(roots)}

        def label(i):
            return number[self.find(i)]

        nodes = [
            None if self.arrow[i] is None else tuple(map(label, self.arrow[i]))
            for i in roots
        ]
        return (
            nodes,
            label(root),
            {label(i) for i in self.lambdas},
            {label(i) for i in self.calls},
        )


def term_graph(term):
    """i is a variable, ['lam', body] an abstraction, ['app', f, u] an application."""
    eq = Equations()
    free = {}

    def visit(t, ctx):
        if type(t) is int and t >= 0:
            if t < len(ctx):
                return ctx[-1 - t]
            index = t - len(ctx)
            if index not in free:
                free[index] = eq.node()
            return free[index]
        if isinstance(t, (list, tuple)) and len(t) == 2 and t[0] == "lam":
            binder = eq.node()
            value = eq.node((binder, visit(t[1], ctx + [binder])))
            eq.lambdas.add(value)
            return value
        if isinstance(t, (list, tuple)) and len(t) == 3 and t[0] == "app":
            fn, arg = visit(t[1], ctx), visit(t[2], ctx)
            result = eq.node()
            eq.equations.append((fn, eq.node((arg, result))))
            eq.calls.add(fn)
            return result
        raise ValueError(
            "expected a nonnegative variable, ['lam',body] or ['app',fn,arg]"
        )

    return eq.graph(visit(term, []))


def classify(nodes):
    """Return an odd closed walk, if any. Keep the root and parity separate."""
    if not has_cycle_inside(nodes, range(len(nodes))):
        return "simple", []
    cyclic = False
    for start in range(len(nodes)):
        initial = (start, 0)
        seen = {initial: None}
        queue = deque([initial])
        while queue:
            node, parity = state = queue.popleft()
            if nodes[node] is None:
                continue
            for slot, child in enumerate(nodes[node]):
                target = (child, parity ^ int(slot == 0))
                if child == start:
                    cyclic = True
                if target in seen:
                    continue
                seen[target] = (state, slot)
                if target == (start, 1):
                    walk = []
                    while target != initial:
                        prev, edge = seen[target]
                        walk.append(
                            [prev[0], "input" if edge == 0 else "output", target[0]]
                        )
                        target = prev
                    return "negative_cycle", walk[::-1]
                queue.append(target)
    return ("positive_recursive" if cyclic else "simple"), []


def has_cycle_inside(nodes, allowed):
    """Iterative topological deletion in the subgraph induced by allowed."""
    incoming = {i: 0 for i in allowed}
    for i in allowed:
        for child in nodes[i] or ():
            if child in allowed:
                incoming[child] += 1
    ready = deque(i for i in allowed if incoming[i] == 0)
    removed = 0
    while ready:
        i = ready.popleft()
        removed += 1
        for child in nodes[i] or ():
            if child in allowed:
                incoming[child] -= 1
                if incoming[child] == 0:
                    ready.append(child)
    return removed != len(allowed)


def omega_filter(nodes, lambdas, calls):
    status, walk = classify(nodes)
    if status != "positive_recursive":
        return status
    if not has_cycle_inside(nodes, lambdas):
        return "unfold_only"
    if not has_cycle_inside(nodes, calls):
        return "fold_only"
    if not has_cycle_inside(nodes, lambdas & calls):
        return "indexed_mixed"
    return "unresolved"


def replace(expr, i, value):
    tag = expr[0]
    if tag == "ref":
        return value if expr[1] == i else expr
    if tag == "atom":
        return expr
    if tag == "mu":
        return expr if expr[1] == i else ("mu", expr[1], replace(expr[2], i, value))
    return ("arr", replace(expr[1], i, value), replace(expr[2], i, value))


def positive_in(expr, i, sign=True):
    tag = expr[0]
    if tag == "ref":
        return expr[1] != i or sign
    if tag == "atom":
        return True
    if tag == "mu":
        return expr[1] == i or positive_in(expr[2], i, sign)
    return positive_in(expr[1], i, not sign) and positive_in(expr[2], i, sign)


def well_formed(expr, bound=()):
    tag = expr[0]
    if tag == "ref":
        return expr[1] in bound
    if tag == "atom":
        return True
    if tag == "mu":
        return positive_in(expr[2], expr[1]) and well_formed(
            expr[2], bound + (expr[1],)
        )
    return well_formed(expr[1], bound) and well_formed(expr[2], bound)


def certificate(nodes):
    """Finite source types. Each arrow node unfolds *once* to its two assigned children."""

    def use(i):
        return ("atom", i) if nodes[i] is None else ("ref", i)

    pending = {
        i: ("arr", use(edge[0]), use(edge[1]))
        for i, edge in enumerate(nodes)
        if edge is not None
    }
    eliminated = {}
    for i in list(pending):
        body = pending.pop(i)
        if not positive_in(body, i):
            raise ValueError("negative recursive occurrence")
        value = ("mu", i, body)
        eliminated[i] = value
        pending = {v: replace(rhs, i, value) for v, rhs in pending.items()}
    types = {i: ("atom", i) for i, e in enumerate(nodes) if e is None}
    for i in reversed(eliminated):
        value = eliminated[i]
        for j, replacement in types.items():
            value = replace(value, j, replacement)
        types[i] = value
    result = [types[i] for i in range(len(nodes))]
    verify(nodes, result)
    return result


def verify(nodes, types):
    if len(nodes) != len(types) or not all(well_formed(t) for t in types):
        raise ValueError("ill-formed source type in certificate")
    for i, edge in enumerate(nodes):
        if edge is not None:
            t = types[i]
            if t[0] != "mu" or replace(t[2], t[1], t) != (
                "arr",
                types[edge[0]],
                types[edge[1]],
            ):
                raise ValueError(f"head unfold at node {i} failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("term", help='JSON, e.g. \'["lam",["app",0,0]]\'')
    parser.add_argument(
        "--types",
        action="store_true",
        help="construct and replay finite μ types (can be large)",
    )
    args = parser.parse_args()
    try:
        nodes, root, lambdas, calls = term_graph(json.loads(args.term))
        status, walk = classify(nodes)
        result = {
            "status": status,
            "root": root,
            "nodes": nodes,
            "odd_walk": walk,
            "omega_filter": omega_filter(nodes, lambdas, calls),
        }
        if args.types and not walk:
            result["types"] = certificate(nodes)
    except (TypeError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
