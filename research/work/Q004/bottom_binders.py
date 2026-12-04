"""Check System F typings obtained by assigning selected lambda binders ∀X.X."""

from itertools import combinations
from signed_graph import Equations, has_cycle_inside


def binder_paths(term):
    """Paths use 0 for a body/function and 1 for an argument."""
    if isinstance(term, int):
        return []
    if term[0] == "lam":
        return [()] + [(0,) + p for p in binder_paths(term[1])]
    return [(0,) + p for p in binder_paths(term[1])] + [
        (1,) + p for p in binder_paths(term[2])
    ]


def type_with_bottom(term, marked):
    """Return finite types as an acyclic sharing graph, or None for this marking."""
    marked = set(marked)
    eq = Equations()
    bottom = eq.node()
    declarations = {}
    occurrences = {}

    def visit(t, path, ctx):
        if isinstance(t, int):
            if t < 0 or t >= len(ctx):
                raise ValueError("the System F search expects a closed term")
            decl, chosen = ctx[-1 - t]
            result = eq.node() if chosen else decl
        elif t[0] == "lam":
            chosen = path in marked
            entry = bottom if chosen else eq.node()
            declarations[path] = entry
            body = visit(t[1], path + (0,), ctx + [(entry, chosen)])
            result = eq.node((entry, body))
        else:
            fn = visit(t[1], path + (0,), ctx)
            arg = visit(t[2], path + (1,), ctx)
            result = eq.node()
            eq.equations.append((fn, eq.node((arg, result))))
        occurrences[path] = result
        return result

    root = visit(term, (), [])
    if not marked.issubset(declarations):
        raise ValueError("unknown lambda binder path")
    nodes, root, _, _ = eq.graph(root)
    label = {i: j for j, i in enumerate(i for i, p in enumerate(eq.parent) if p == i)}

    def index(i):
        return label[eq.find(i)]

    if nodes[index(bottom)] is not None or has_cycle_inside(nodes, range(len(nodes))):
        return None
    # Interpret every unforced atom (including the designated bottom) by ∀X.X.
    # Replay checks the actual term with explicit finite types, independently of its equations.
    memo = {}

    def meaning(i):
        if i not in memo:
            edge = nodes[i]
            memo[i] = "bot" if edge is None else tuple(meaning(j) for j in edge)
        return memo[i]

    types = {p: meaning(index(node)) for p, node in occurrences.items()}
    inputs = {p: meaning(index(node)) for p, node in declarations.items()}

    def check(t, path, ctx):
        a = types[path]
        if isinstance(t, int):
            decl = ctx[-1 - t]
            ok = decl == a or decl == "bot"
        elif t[0] == "lam":
            d = inputs[path]
            ok = a == (d, check(t[1], path + (0,), ctx + [d]))
        else:
            f = check(t[1], path + (0,), ctx)
            u = check(t[2], path + (1,), ctx)
            ok = f == (u, a)
        if not ok:
            raise ValueError("System F certificate replay failed")
        return a

    check(term, (), [])
    return {
        "marked": sorted(marked),
        "result": meaning(root),
        "types": types,
        "inputs": inputs,
    }


def find_typing(term, budget=1):
    paths = binder_paths(term)
    for size in range(budget + 1):
        for marked in combinations(paths, size):
            witness = type_with_bottom(term, marked)
            if witness is not None:
                return witness
    return None
